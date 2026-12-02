import PuddingCore.MarkdownFormat

/-! YAML as a file format. A document parses into a database value and a layout. Mappings are
constructors named `Yaml.map` whose arguments are the keys, so a mapping matches a Lean structure through
a rule, and its key order is layout. Sequences are sequences, strings are strings, whole numbers are
numbers, and `true`/`false` are Lean's `Bool` constructors. Comments, indentation, quoting and key order
are the layout. `Format.checked` makes the format laws hold; anything the parser does not reproduce is
kept as a raw document. Anchors, aliases, tags, multi-line plain scalars and multiple documents are not
supported yet. -/

namespace Pudding.YamlFormat
open PuddingDB
open MarkdownFormat (Layout spaces slice)

def mapName := "Yaml.map"
def nullValue : Value := .ctor "Yaml.null" #[]
def floatValue (t : String) : Value := .ctor "Yaml.float" #[("text", .str t)]
def boolValue (b : Bool) : Value := .ctor (if b then "Bool.true" else "Bool.false") #[]

/-! ### Scalars -/

def isDigitStr (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- What a plain scalar means, by YAML 1.2's core schema. -/
def resolve (s : String) : Value :=
  if s.isEmpty || s == "~" || s == "null" || s == "Null" || s == "NULL" then nullValue
  else if s == "true" || s == "True" || s == "TRUE" then boolValue true
  else if s == "false" || s == "False" || s == "FALSE" then boolValue false
  else
    let unsigned := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
    let neg := s.startsWith "-"
    if isDigitStr unsigned then .int (if neg then -(unsigned.toNat! : Int) else unsigned.toNat!)
    else if s.startsWith "0x" && s.length > 2 && (s.drop 2).all Char.isHexDigit then
      .int ((s.drop 2).foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0 : Nat)
    else if s.startsWith "0o" && s.length > 2 && (s.drop 2).all (fun c => c ≥ '0' && c ≤ '7') then
      .int ((s.drop 2).foldl (fun n c => n * 8 + (c.toNat - 48)) 0 : Nat)
    else
      let isFloat := Id.run do
        let t := unsigned
        if t == ".inf" || t == ".Inf" || t == ".INF" then return true
        if s == ".nan" || s == ".NaN" || s == ".NAN" then return true
        let (mant, ex) := match t.splitOn "e" with
          | [m, e] => (m, some e)
          | _ => match t.splitOn "E" with
            | [m, e] => (m, some e)
            | _ => (t, none)
        let mantOk := match mant.splitOn "." with
          | [a, b] => (a.all Char.isDigit) && (b.all Char.isDigit) && !(a.isEmpty && b.isEmpty)
          | [a] => isDigitStr a && ex.isSome
          | _ => false
        let exOk := match ex with
          | none => true
          | some e => isDigitStr ((e.dropWhile (fun c => c == '-' || c == '+')).toString) &&
              (e.takeWhile (fun c => c == '-' || c == '+')).length ≤ 1
        return mantOk && exOk
      if isFloat then floatValue s else .str s

def indicators := "-?:,[]{}#&*!|>'\"%@`"

/-- Whether a string can be written plain and read back as the same string. -/
def plainOk (s : String) (inFlow : Bool) : Bool :=
  !s.isEmpty && resolve s == .str s && !indicators.toList.contains s.front && s.front != ' ' &&
    s.back != ' ' && s.back != ':' && (s.splitOn ": ").length == 1 && (s.splitOn " #").length == 1 &&
    s.toList.all (fun c => c.toNat ≥ 32 && c != '\x7f') &&
    (!inFlow || !s.toList.any (fun c => ",[]{}".toList.contains c))

def doubleQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t" else if c.toNat < 32 then s!"\\x{String.ofList (Nat.toDigits 16 c.toNat)}"
    else c.toString) ++ "\""

/-- A scalar the default way. -/
def defaultScalar (v : Value) (inFlow : Bool) : Option String :=
  match v with
  | .str s => some (if plainOk s inFlow then s else doubleQuote s)
  | .int n => some (toString n)
  | .ctor "Bool.true" #[] => some "true"
  | .ctor "Bool.false" #[] => some "false"
  | .ctor "Yaml.null" #[] => some "null"
  | .ctor "Yaml.float" #[("text", .str t)] => if resolve t == v then some t else none
  | _ => none

/-- Read a quoted scalar starting at `i`: its value and where it ends. -/
def quoted (cs : Array Char) (i : Nat) : Option (String × Nat) := Id.run do
  let q := cs[i]!
  let mut out := ""
  let mut j := i + 1
  while j < cs.size do
    let c := cs[j]!
    if q == '\'' then
      if c == '\'' then
        if cs[j + 1]? == some '\'' then
          out := out.push '\''
          j := j + 2
        else return some (out, j + 1)
      else
        out := out.push c
        j := j + 1
    else
      if c == '"' then return some (out, j + 1)
      if c == '\\' then
        match cs[j + 1]? with
        | some 'n' => out := out.push '\n'
        | some 't' => out := out.push '\t'
        | some '\\' => out := out.push '\\'
        | some '"' => out := out.push '"'
        | some '/' => out := out.push '/'
        | some '0' => out := out.push '\x00'
        | some ' ' => out := out.push ' '
        | _ => return none
        j := j + 2
      else
        out := out.push c
        j := j + 1
  return none

/-! ### Flow collections on one line -/

mutual
/-- A flow value at `i`: the value and where it ends. -/
partial def flowValue (cs : Array Char) (i : Nat) : Option (Value × Nat) := do
  let i := skipSpaces cs i
  match cs[i]? with
  | some '[' =>
    let mut items := #[]
    let mut j := skipSpaces cs (i + 1)
    if cs[j]? == some ']' then return (.seq #[], j + 1)
    repeat
      let (v, k) ← flowValue cs j
      items := items.push v
      let k := skipSpaces cs k
      match cs[k]? with
      | some ',' => j := skipSpaces cs (k + 1)
      | some ']' => return (.seq items, k + 1)
      | _ => none
    none
  | some '{' =>
    let mut entries : Array (String × Value) := #[]
    let mut j := skipSpaces cs (i + 1)
    if cs[j]? == some '}' then return (.ctor mapName #[], j + 1)
    repeat
      let (key, k) ← flowKey cs j
      let k := skipSpaces cs k
      if cs[k]? != some ':' then none
      let (v, k) ← flowValue cs (k + 1)
      entries := entries.push (key, v)
      let k := skipSpaces cs k
      match cs[k]? with
      | some ',' => j := skipSpaces cs (k + 1)
      | some '}' =>
        let sorted := entries.qsort (·.1 < ·.1)
        if (sorted.toList.map (·.1)).eraseDups.length != sorted.size then none
        return (.ctor mapName sorted, k + 1)
      | _ => none
    none
  | some '"' | some '\'' => do
    let (s, k) ← quoted cs i
    return (.str s, k)
  | _ =>
    let mut k := i
    while k < cs.size && !",[]{}".contains cs[k]! && !(cs[k]! == ':' && (cs[k + 1]?.all (· == ' '))) &&
        !(cs[k]! == '#' && k > 0 && cs[k - 1]! == ' ') do k := k + 1
    let text := (slice cs i k).trimAsciiEnd.toString
    if text.isEmpty || "&*!|>%@`?".contains text.front then none
    return (resolve text, k)
partial def flowKey (cs : Array Char) (i : Nat) : Option (String × Nat) := do
  match cs[i]? with
  | some '"' | some '\'' => quoted cs i
  | _ =>
    let mut k := i
    while k < cs.size && !",[]{}:".contains cs[k]! do k := k + 1
    let text := (slice cs i k).trimAsciiEnd.toString
    if text.isEmpty then none
    return (text, k)
partial def skipSpaces (cs : Array Char) (i : Nat) : Nat :=
  if cs[i]? == some ' ' then skipSpaces cs (i + 1) else i
end

/-- A flow value the default way. -/
partial def defaultFlow (v : Value) : Option String :=
  match v with
  | .seq xs => do return "[" ++ ", ".intercalate (← xs.toList.mapM defaultFlow) ++ "]"
  | .ctor "Yaml.map" args => do
    let parts ← args.toList.mapM fun (k, w) => do return keyText k ++ ": " ++ (← defaultFlow w)
    return "{" ++ ", ".intercalate parts ++ "}"
  | v => defaultScalar v true
where
  keyText (k : String) : String := if plainOk k true then k else doubleQuote k

/-! ### Block structure

A mapping's layout is `node keys entries`, with the keys in their written order. An entry's layout is
`node #[gap, key, colon, trailing] #[value]`: the comment and blank lines before it, the key as written,
everything from the colon to the value (including the line break and indentation before a nested block),
and the comment after an inline value. A sequence item's layout is `node #[gap, dash] #[value]`. -/

def indentOf (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length
def isGap (line : String) : Bool :=
  let t := line.trimAscii.toString
  t.isEmpty || t.startsWith "#"
def gapText (lines : Array String) (a b : Nat) : String :=
  String.join ((lines.extract a b).toList.map (· ++ "\n"))
def trailingSpaces (s : String) : Nat := (s.toList.reverse.takeWhile (· == ' ')).length
def isDash (rest : String) : Bool := rest.startsWith "- " || rest == "-"

/-- A line's key, if it starts a mapping entry at column `c`: the key, its spelling, and the rest of
the line after the colon. -/
def entryKey (line : String) (c : Nat) : Option (String × String × String) := do
  let cs := line.toList.toArray
  if indentOf line != c then none
  match cs[c]? with
  | some '"' | some '\'' =>
    let (k, e) ← quoted cs c
    if cs[e]? != some ':' || !(cs[e + 1]?.all (· == ' ')) then none
    return (k, slice cs c e, slice cs (e + 1) cs.size)
  | some ch =>
    if "?[]{}#&*!|>%@`,'\"".contains ch then none
    if ch == '-' && (cs[c + 1]?.all (· == ' ')) then none
    let mut j := c
    while j < cs.size && !(cs[j]! == ':' && (cs[j + 1]?.all (· == ' '))) do
      if cs[j]! == '#' && j > c && cs[j - 1]! == ' ' then none
      j := j + 1
    if j ≥ cs.size then none
    let key := (slice cs c j).trimAsciiEnd.toString
    if key.isEmpty || key.length != j - c then none
    return (key, key, slice cs (j + 1) cs.size)
  | none => none

/-- An inline value with an optional comment: the value, its spelling, and the text after it. -/
def inlineValue (rest : String) : Option (Value × String × String) := do
  let cs := rest.toList.toArray
  let (v, e) ← match cs[0]? with
    | some '[' | some '{' => flowValue cs 0
    | some '"' | some '\'' => do let (s, e) ← quoted cs 0; pure (Value.str s, e)
    | some c =>
      if "&*!|>%@`?#".contains c || isDash rest then none else
      let mut k := 0
      while k < cs.size && !(cs[k]! == '#' && k > 0 && cs[k - 1]! == ' ') do k := k + 1
      let text := (slice cs 0 k).trimAsciiEnd.toString
      if (text.splitOn ": ").length > 1 || text.endsWith ":" || text.contains '\t' then none
      pure (resolve text, text.length)
    | none => none
  let after := slice cs e cs.size
  if !(after.trimAscii.isEmpty || (after.startsWith " " && after.trimAscii.toString.startsWith "#")) then none
  return (v, slice cs 0 e, after)

/-- Gap lines from `j`: blank lines and comments. -/
partial def gapFrom (lines : Array String) (j : Nat) : Nat :=
  if j < lines.size && isGap lines[j]! then gapFrom lines (j + 1) else j

/-- Fold the lines of a `>` block scalar, without its indentation: a line break between two lines of
text is a space, blank lines between them are line breaks, and lines indented further keep their
breaks. -/
def fold (body : Array String) : String := Id.run do
  let more := fun (l : String) => l.startsWith " " || l.startsWith "\t"
  let mut out := ""
  let mut prev : Option String := none
  let mut blanks := 0
  for l in body do
    if l.isEmpty then blanks := blanks + 1; continue
    match prev with
    | none => out := String.join (List.replicate blanks "\n") ++ l
    | some p =>
      let kept := more p || more l
      let breaks := if kept then blanks + 1 else blanks
      out := out ++ (if breaks == 0 then " " else String.join (List.replicate breaks "\n")) ++ l
    prev := some l
    blanks := 0
  return out

/-- The lines of a folded scalar after its text changes from `old` to `new`: lines wholly before or after
the change stay as they are, and the lines the change touches become one line. `none` if that does not
fold to `new`. -/
def refold (body : Array String) (old new : String) : Option (Array String) := do
  let o := old.toList.toArray
  let n := new.toList.toArray
  let mut p := 0
  while p < o.size && p < n.size && o[p]! == n[p]! do p := p + 1
  let mut q := 0
  while q < o.size - p && q < n.size - p && o[o.size - 1 - q]! == n[n.size - 1 - q]! do q := q + 1
  -- Each line of text, with where it starts and ends in the old text.
  let mut spans : Array (Nat × Nat × Nat) := #[]
  for k in [0:body.size] do
    if body[k]!.isEmpty then continue
    let upTo := (fold (body.extract 0 (k + 1))).length
    spans := spans.push (k, upTo - body[k]!.length, upTo)
  let touched := spans.filter fun (_, a, b) => b ≥ p && a ≤ o.size - q
  let (first, a, _) ← touched[0]?
  let (last, _, b) ← touched.back?
  let middle := String.ofList (n.extract a (n.size - (o.size - b))).toList
  if middle.contains '\n' || middle.isEmpty || middle.startsWith " " || middle.startsWith "\t" then none
  let lines := body.extract 0 first ++ #[middle] ++ body.extract (last + 1) body.size
  if fold lines == new then some lines else none


mutual
/-- Parse the block node whose first line is `i`, at column `c`: its value, its layout and the first
line after it. -/
partial def block (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let line := lines[i]!
  let rest := (line.drop c).toString
  if isDash rest then seqAt lines i c
  else if (entryKey line c).isSome then mapAt lines i c
  else
    let (v, spelling, after) ← inlineValue rest
    return (v, Layout.node #["scalar", spelling, after] #[], i + 1)

partial def mapAt (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let mut entries : Array (String × Value) := #[]
  let mut keys : Array String := #[]
  let mut layouts : Array Layout := #[]
  let mut j := i
  repeat
    let g := gapFrom lines j
    if g ≥ lines.size || indentOf lines[g]! < c then break
    if indentOf lines[g]! > c then none
    let some (key, spelling, rest) := entryKey lines[g]! c | break
    if keys.contains key then none
    let (value, vl, colon, trailing, next) ← entryValue lines g c rest
    entries := entries.push (key, value)
    keys := keys.push key
    layouts := layouts.push (.node #[gapText lines j g, spelling, colon, trailing] #[vl])
    j := next
  if entries.isEmpty then none
  return (.ctor mapName (entries.qsort (·.1 < ·.1)), .node keys layouts, j)

/-- The value after `key:`. -/
partial def entryValue (lines : Array String) (g c : Nat) (rest : String) :
    Option (Value × Layout × String × String × Nat) := do
  let trimmed := rest.trimAscii.toString
  let sp := (rest.toList.takeWhile (· == ' ')).length
  if trimmed.isEmpty || trimmed.startsWith "#" then
    let k := gapFrom lines (g + 1)
    let nested := k < lines.size && (indentOf lines[k]! > c ||
      (indentOf lines[k]! == c && isDash (lines[k]!.drop c).toString))
    if nested then
      let col := indentOf lines[k]!
      let (v, l, next) ← block lines k col
      return (v, l, ":" ++ rest ++ "\n" ++ gapText lines (g + 1) k ++ spaces col, "", next)
    else return (nullValue, .node #["empty"] #[], ":" ++ rest, "", g + 1)
  else if trimmed.startsWith "|" then
    let (v, l, next) ← literal lines g c rest
    return (v, l, ":", "", next)
  else if trimmed.startsWith ">" then
    let (v, l, next) ← folded lines g c rest
    return (v, l, ":", "", next)
  else
    let (v, spelling, after) ← inlineValue (rest.drop sp).toString
    return (v, .node #["scalar", spelling] #[], ":" ++ spaces sp, after, g + 1)

/-- A folded block scalar `>` or `>-`, indented more than `c`. The layout keeps its lines, since many
spellings fold to the same text. -/
partial def folded (lines : Array String) (g c : Nat) (rest : String) : Option (Value × Layout × Nat) := do
  let header := rest.trimAscii.toString
  if header != ">" && header != ">-" then none
  let mut k := g + 1
  while k < lines.size && (lines[k]!.trimAscii.isEmpty || indentOf lines[k]! > c) do k := k + 1
  let some first := (lines.extract (g + 1) k).find? (!·.trimAscii.isEmpty) | none
  let ind := indentOf first
  while k > g + 1 && lines[k - 1]!.trimAscii.isEmpty && lines[k - 1]!.length ≤ ind do k := k - 1
  let body := lines.extract (g + 1) k
  if body.isEmpty then none
  if ind ≤ c || body.any (fun l => !l.isEmpty && indentOf l < ind) then none
  -- Blank lines inside must be empty, so that the layout's lines say exactly what they hold.
  if body.any (fun l => l.trimAscii.isEmpty && !l.isEmpty) then none
  let inner := body.map fun l => (l.drop ind).toString
  let text := fold inner
  let source := String.intercalate "\n" inner.toList
  return (.str (if header == ">" then text ++ "\n" else text), .node #["folded", rest, spaces ind, source] #[], k)

/-- A literal block scalar `|` or `|-`, indented more than `c`. -/
partial def literal (lines : Array String) (g c : Nat) (rest : String) : Option (Value × Layout × Nat) := do
  let header := rest.trimAscii.toString
  if header != "|" && header != "|-" then none
  let mut k := g + 1
  while k < lines.size && (lines[k]!.trimAscii.isEmpty || indentOf lines[k]! > c) do k := k + 1
  let some first := (lines.extract (g + 1) k).find? (!·.trimAscii.isEmpty) | none
  let ind := indentOf first
  -- Trailing lines with nothing past the indentation are not part of the text.
  while k > g + 1 && lines[k - 1]!.trimAscii.isEmpty && lines[k - 1]!.length ≤ ind do k := k - 1
  let body := lines.extract (g + 1) k
  if body.isEmpty then none
  if ind ≤ c || body.any (fun l => !l.isEmpty && indentOf l < ind) then none
  let text := String.intercalate "\n" (body.toList.map fun l => (l.drop ind).toString)
  return (.str (if header == "|" then text ++ "\n" else text), .node #["literal", rest, spaces ind] #[], k)

partial def seqAt (lines : Array String) (i c : Nat) : Option (Value × Layout × Nat) := do
  let mut items : Array Value := #[]
  let mut layouts : Array Layout := #[]
  let mut j := i
  repeat
    let g := gapFrom lines j
    if g ≥ lines.size || indentOf lines[g]! != c || !isDash (lines[g]!.drop c).toString then break
    let after := (lines[g]!.drop (c + 1)).toString
    let sp := (after.toList.takeWhile (· == ' ')).length
    let content := (after.drop sp).toString
    if content.isEmpty || content.startsWith "#" then
      let k := gapFrom lines (g + 1)
      if k < lines.size && indentOf lines[k]! > c then
        let col := indentOf lines[k]!
        let (v, l, next) ← block lines k col
        items := items.push v
        layouts := layouts.push (.node #[gapText lines j g, "-" ++ after ++ "\n" ++ gapText lines (g + 1) k ++ spaces col] #[l])
        j := next
      else
        items := items.push nullValue
        layouts := layouts.push (.node #[gapText lines j g, "-" ++ after] #[.node #["empty"] #[]])
        j := g + 1
    else
      -- The item starts on the dash's line: read it as if the dash were a space.
      let col := c + 1 + sp
      let (v, l, next) ← block (lines.set! g (spaces col ++ content)) g col
      items := items.push v
      layouts := layouts.push (.node #[gapText lines j g, "-" ++ spaces sp] #[l])
      j := next
  if items.isEmpty then none
  return (.seq items, .node #[] layouts, j)
end

/-! ### Printing -/

def nonEmptyCollection : Value → Bool
  | .ctor "Yaml.map" args => !args.isEmpty
  | .seq items => !items.isEmpty
  | _ => false

/-- An inline scalar or flow collection, using its old spelling if that still reads as the value. -/
def printInline (v : Value) (l : Layout) (inFlow : Bool := false) : Option String :=
  match l with
  | .node #["scalar", spelling, after] #[] =>
    -- A scalar on its own line, with the comment after it.
    let text := if (inlineValue spelling).map (·.1) == some v then spelling
      else ((defaultScalar v inFlow).orElse fun _ => defaultFlow v).getD ""
    let after := if after.isEmpty || (after.startsWith " " && after.trimAscii.toString.startsWith "#") then after else ""
    if text.isEmpty then none else some (text ++ after)
  | .node #["scalar", spelling] #[] =>
    if (inlineValue spelling).map (·.1) == some v then some spelling
    else (defaultScalar v inFlow).orElse fun _ => defaultFlow v
  | _ => (defaultScalar v inFlow).orElse fun _ => defaultFlow v

mutual
/-- Print a block node at column `c`, without the indentation of its first line. -/
partial def printNode (v : Value) (l : Layout) (c : Nat) : Option String :=
  match v with
  | .ctor "Yaml.map" args => if args.isEmpty then some "{}" else printMap args l c
  | .seq items => if items.isEmpty then some "[]" else printSeq items l c
  | v => printInline v l

partial def printMap (args : Array (String × Value)) (l : Layout) (c : Nat) : Option String := do
  let (keys, children) := match l with
    | .node ks cs => (ks, cs)
    | _ => (#[], #[])
  let order := keys.filter (fun k => args.any (·.1 == k)) ++
    (args.map (·.1)).filter (fun k => !keys.contains k)
  let mut out := ""
  for (key, n) in order.zipIdx do
    let some (_, value) := args.find? (·.1 == key) | none
    let el := match keys.findIdx? (· == key) with
      | some idx => children.getD idx .dflt
      | none => .dflt
    let (gap, spelling, colon, trailing, vl) := match el with
      | .node #[gap, sp, colon, trailing] #[vl] => (gap, sp, colon, trailing, vl)
      | _ => ("", "", "", "", Layout.dflt)
    let keyText := if (entryKey (spelling ++ ":") 0).map (·.1) == some key then spelling
      else if (entryKey (key ++ ":") 0).map (·.1) == some key then key else doubleQuote key
    out := out ++ (if n == 0 then gap else "\n" ++ gap ++ spaces c) ++ keyText ++ (← printValue value vl colon trailing c)
  return out

/-- Everything after a key: the colon, the value and any comment. -/
partial def printValue (value : Value) (vl : Layout) (colon trailing : String) (c : Nat) : Option String := do
  match vl, value with
  | .node #["empty"] #[], .ctor "Yaml.null" #[] =>
    return if colon.startsWith ":" && !colon.contains '\n' then colon else ":"
  | .node #["literal", header, ind] #[], .str s =>
    let h := header.trimAscii.toString
    if !s.isEmpty && ((h == "|" && s.endsWith "\n") || (h == "|-" && !s.endsWith "\n")) &&
        !s.startsWith " " && ind.length > c then
      let body := if h == "|" then (s.dropEnd 1).toString else s
      if body.endsWith "\n" then return (": " ++ doubleQuote s) else
      return ":" ++ header ++ "\n" ++ "\n".intercalate ((body.splitOn "\n").map fun line =>
        if line.isEmpty then "" else ind ++ line)
    else return ": " ++ (← printInline value .dflt)
  | .node #["folded", header, ind, source] #[], .str s =>
    -- The lines as written, if they still fold to this text; otherwise the text, quoted.
    -- After an edit, only the lines the change touches are rewritten.
    let h := header.trimAscii.toString
    let lines := (source.splitOn "\n").toArray
    let text := fold lines
    let wanted := if h == ">" then (if s.endsWith "\n" then some (s.dropEnd 1).toString else none) else some s
    let lines := match wanted with
      | some w => if w == text then some lines else refold lines text w
      | none => none
    match lines with
    | some (lines : Array String) =>
      if ind.length > c then
        return ":" ++ header ++ "\n" ++ "\n".intercalate (lines.toList.map fun (line : String) =>
          if line.isEmpty then "" else ind ++ line)
      else return ": " ++ (← printInline value .dflt)
    | none => return ": " ++ (← printInline value .dflt)
  | .node #["scalar", _] #[], _ =>
    let text ← printInline value vl
    let colon := if colon.startsWith ":" && colon.length ≥ 2 && colon.all (fun ch => ch == ':' || ch == ' ') then colon else ": "
    let trailing := if trailing.isEmpty || (trailing.startsWith " " && trailing.trimAscii.toString.startsWith "#") then trailing else ""
    return colon ++ text ++ trailing
  | _, _ =>
    if nonEmptyCollection value then
      let col := if colon.startsWith ":" && colon.contains '\n' then trailingSpaces colon else c + 2
      let colon := if colon.startsWith ":" && colon.contains '\n' then colon else ":\n" ++ spaces col
      return colon ++ (← printNode value vl col)
    else return ": " ++ (← printInline value .dflt)

partial def printSeq (items : Array Value) (l : Layout) (c : Nat) : Option String := do
  let children := match l with | .node _ cs => cs | _ => #[]
  let mut out := ""
  for (item, n) in items.zipIdx do
    let (gap, dash, vl) := match children.getD n .dflt with
      | .node #[gap, dash] #[vl] => (gap, dash, vl)
      | _ => ("", "- ", Layout.dflt)
    let text ← match vl, item with
      | .node #["empty"] #[], .ctor "Yaml.null" #[] => some dash
      | _, _ =>
        if dash.startsWith "-" && dash.contains '\n' && nonEmptyCollection item then do
          let col := trailingSpaces dash
          pure (dash ++ (← printNode item vl col))
        else
          let dash := if dash.startsWith "-" && dash.length ≥ 2 && (dash.drop 1).all (· == ' ') then dash else "- "
          do pure (dash ++ (← printNode item vl (c + dash.length)))
    out := out ++ (if n == 0 then gap else "\n" ++ gap ++ spaces c) ++ text
  return out
end

/-! ### Documents -/

def parseDoc (s : String) : Option (Value × Layout) := do
  let lines := (s.splitOn "\n").toArray
  -- Tabs cannot indent, and only one document is supported.
  if lines.any (fun l => (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).contains '\t') then none
  let markers := lines.filter fun l => l.startsWith "---" || l.startsWith "..."
  if markers.size > 1 || markers.any (· != "---") then none
  let mut k := gapFrom lines 0
  if lines[k]? == some "---" then k := gapFrom lines (k + 1)
  if k ≥ lines.size then return (nullValue, .node #[s, "", "empty"] #[])
  if indentOf lines[k]! != 0 then none
  let (v, l, next) ← block lines k 0
  let rest := lines.extract next lines.size
  if rest.any (fun line => !isGap line) then none
  let suffix := if next ≥ lines.size then "" else "\n" ++ "\n".intercalate rest.toList
  return (v, .node #[gapText lines 0 k, suffix] #[l])

def printDoc (v : Value) (l : Layout) : Option String := do
  match l with
  | .node #[s, "", "empty"] #[] => if v == nullValue then some s else return (← printNode v .dflt 0) ++ "\n"
  | .node #[pre, suffix] #[rl] => return pre ++ (← printNode v rl 0) ++ suffix
  | _ => return (← printNode v .dflt 0) ++ "\n"

def rawValue (s : String) : Value := .ctor "Yaml.raw" #[("source", .str s)]
def unrawValue : Value → Option String
  | .ctor "Yaml.raw" #[("source", .str s)] => some s
  | _ => none

/-- YAML files. Both format laws hold, whatever the parser does. -/
def format : PuddingDB.Format Value (Option Layout) :=
  PuddingDB.Format.checked
    (fun s => (parseDoc s).getD (nullValue, .node #["unparsed"] #[]))
    printDoc (fun _ => .dflt) rawValue unrawValue (fun _ => rfl)

end Pudding.YamlFormat
