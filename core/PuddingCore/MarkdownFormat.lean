import PuddingCore.Markdown
import PuddingDB

/-! Markdown as a file format. A file parses into blocks, which are the semantic tree the database stores,
and a layout, which holds only the spelling the blocks do not record: which emphasis marker was used,
how a list item was indented, where escapes were written. Most of a layout is `dflt`, the default
spelling, so the database stores very little of it.

Printing blocks with their layout gives the file back byte for byte. Printing changed blocks with an old
layout keeps the spelling of every part that did not change. `Format.checked` checks both directions, so
the format laws hold whatever this parser does; a block the parser cannot reproduce is kept as `raw`.

The parser follows CommonMark and GitHub's extensions for the constructs the CMS uses, plus `$math$`,
`[[name]]` and the outline's fenced blocks. -/

namespace Pudding.MarkdownFormat

/-- Text spelled differently from the default way, starting at a character of the text's value. -/
structure Spelling where
  start : Nat
  length : Nat
  source : String
  deriving Inhabited, BEq, Repr, PuddingDB.Encode, PuddingDB.Decode

/-- The spelling a tree does not record: literal pieces of syntax, and the layouts of the children. -/
inductive Layout where
  | dflt
  | node (tokens : Array String) (children : Array Layout)
  /-- A text run: only the characters not spelled the default way. -/
  | spell (spellings : Array Spelling)
  deriving Inhabited, BEq, Repr, PuddingDB.Encode, PuddingDB.Decode

namespace Layout
def tok (l : Layout) (i : Nat) (d : String) : String :=
  match l with
  | .node ts _ => ts.getD i d
  | _ => d
def child (l : Layout) (i : Nat) : Layout :=
  match l with
  | .node _ cs => cs.getD i .dflt
  | _ => .dflt
/-- A layout that spells everything the default way is stored as `dflt`. -/
def mk (tokens defaults : Array String) (children : Array Layout) : Layout :=
  if tokens == defaults && children.all (· == .dflt) then .dflt else .node tokens children
end Layout

/-! ### Characters -/

def isPunct (c : Char) : Bool := "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".contains c
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'
def slice (cs : Array Char) (a b : Nat) : String := String.ofList (cs.extract a b).toList
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')
def rep (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)
def isBlank (line : String) : Bool := line.all fun c => c == ' ' || c == '\t'
def leadingSpaces (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length
def runAt (cs : Array Char) (i : Nat) (c : Char) : Nat := Id.run do
  let mut n := 0
  while cs[i + n]? == some c do n := n + 1
  return n

/-- A document's link reference definitions: each label, normalized, with its destination and title. -/
abbrev Refs := Array (String × String × String)

/-- Labels match ignoring case and how whitespace is spelled. -/
def normalizeLabel (s : String) : String :=
  " ".intercalate (((s.toLower.map fun c => if c == '\t' || c == '\n' then ' ' else c).splitOn " ").filter (!·.isEmpty))

def Refs.find (refs : Refs) (label : String) : Option (String × String) :=
  let k := normalizeLabel label
  if k.isEmpty then none else (refs.find? (·.1 == k)).map (·.2)

/-- Where a piece of inline text is printed. -/
structure Ctx where
  /-- Inside a table cell, where `|` must be escaped. -/
  table : Bool := false
  /-- The document's link reference definitions. -/
  refs : Refs := #[]
  /-- Inside a link's text, where bare addresses are not links. -/
  inLink : Bool := false
  deriving Inhabited

/-! ### Printing inline content the default way -/

private def entityLike (cs : Array Char) (i : Nat) : Bool := Id.run do
  -- `&` followed by letters, digits or `#`, then `;`
  let mut j := i + 1
  while (cs[j]?.map fun c => c.isAlphanum || c == '#') == some true do j := j + 1
  return j > i + 1 && cs[j]? == some ';'

/-- Escape text so that it reads back as the same text. `start` means the text begins a line, and `last`
means nothing follows it on its line. -/
def escapePieces (ctx : Ctx) (s : String) (start last : Bool) (beforeLink := false) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut leading := start
  -- At the start of a line, digits followed by `.` or `)` and a space would start a list.
  let mut escapeAt : Option Nat := none
  if start then
    let digits := (cs.toList.takeWhile Char.isDigit).length
    if digits > 0 && digits < 10 && (cs[digits]? == some '.' || cs[digits]? == some ')') &&
        (cs[digits + 1]? == none || cs[digits + 1]? == some ' ') then
      escapeAt := some digits
  -- The last space or tab of a line would be dropped.
  let trailingFrom := if last then
      (cs.size - (cs.toList.reverse.takeWhile (fun c => c == ' ' || c == '\t')).length) else cs.size
  for i in [0:cs.size] do
    let c := cs[i]!
    let prev := if i == 0 then none else cs[i - 1]?
    let next := cs[i + 1]?
    let ws := c == ' ' || c == '\t'
    if ws && (leading || (i + 1 == cs.size && i ≥ trailingFrom)) then
      out := out.push s!"&#{c.toNat};"
      continue
    if !ws then leading := false
    let atStart := start && i == 0
    -- Text that would read as a bare web address.
    let boundary := fun (k : Nat) => k == 0 || (cs[k - 1]?.map fun p => isWs p || "*_~(".contains p) == some true
    let wordAt := fun (k : Nat) (w : String) => slice cs k (k + w.length) == w
    let bareUrl := !ctx.inLink && (c == ':' && ((i ≥ 4 && wordAt (i - 4) "http:" && boundary (i - 4)) ||
        (i ≥ 5 && wordAt (i - 5) "https:" && boundary (i - 5))) && wordAt (i + 1) "//") ||
      (c == '.' && i ≥ 3 && wordAt (i - 3) "www." && boundary (i - 3))
    let piece :=
      if bareUrl then "\\" ++ c.toString else
      if c == '\n' then "&#10;"
      else if c == '\r' then "&#13;"
      else if "\\`*[]$".contains c then "\\" ++ c.toString
      else if c == '_' then
        if (prev.map Char.isAlphanum) == some true && (next.map Char.isAlphanum) == some true then "_" else "\\_"
      else if c == '<' then
        if (next.map fun n => n.isAlpha || n == '/' || n == '!' || n == '?') == some true then "\\<" else "<"
      else if c == '&' then (if entityLike cs i then "\\&" else "&")
      else if c == '~' then (if next == some '~' || prev == some '~' then "\\~" else "~")
      else if c == '|' && ctx.table then "\\|"
      else if atStart && (c == '#' || c == '>' || c == '|') then "\\" ++ c.toString
      else if atStart && (c == '-' || c == '+' || c == '=') &&
          (next == none || next == some ' ' || next == some '\t' || next == some c) then "\\" ++ c.toString
      else if escapeAt == some i then "\\" ++ c.toString
      else if c == '!' && beforeLink && i + 1 == cs.size then "\\!"
      else c.toString
    out := out.push piece
  return out

def escapeText (ctx : Ctx) (s : String) (start last : Bool) (beforeLink := false) : String :=
  String.join (escapePieces ctx s start last beforeLink).toList

def codeSpan (s : String) : String :=
  let (longest, _) := s.foldl (init := (0, 0)) fun (longest, run) ch =>
    if ch == '`' then (max longest (run + 1), run + 1) else (longest, 0)
  let fence := rep '`' (longest + 1)
  let pad := s.startsWith "`" || s.endsWith "`" || (s.startsWith " " && s.endsWith " " && !s.all (· == ' '))
  fence ++ (if pad then " " ++ s ++ " " else s) ++ fence

def escapeIn (special s : String) : String :=
  String.join (s.toList.map fun c => if special.contains c then "\\" ++ c.toString else c.toString)

def destination (url title : String) : String :=
  let plain := !url.isEmpty && url.all fun c =>
    c.toNat > 32 && !"<>()\\&".contains c && !isWs c
  let dest := if plain then url else "<" ++ escapeIn "\\<>&" url ++ ">"
  "(" ++ dest ++ (if title.isEmpty then "" else " \"" ++ escapeIn "\\\"&" title ++ "\"") ++ ")"

mutual
partial def defaultInline (ctx : Ctx) (x : Inline) (start last : Bool) (beforeLink := false) : String :=
  match x, start, last with
  | .text s, start, last => escapeText ctx s start last beforeLink
  | .entity s, _, _ | .htmlTag s, _, _ => s
  | .softBreak, _, _ => "\n"
  | .hardBreak, _, _ => "\\\n"
  | .code s, _, _ => codeSpan s
  | .emphasis xs, _, _ => "*" ++ defaultInlines ctx xs false false ++ "*"
  | .strong xs, _, _ => "**" ++ defaultInlines ctx xs false false ++ "**"
  | .strike xs, _, _ => "~~" ++ defaultInlines ctx xs false false ++ "~~"
  | .link url title xs, _, _ => "[" ++ defaultInlines { ctx with inLink := true } xs false false ++ "]" ++ destination url title
  | .image url title xs, _, _ => "![" ++ defaultInlines ctx xs false false ++ "]" ++ destination url title
  | .math display _ tex, _, _ => if display then "$$" ++ tex ++ "$$" else "$" ++ tex ++ "$"
  | .hole name, _, _ => "[[" ++ name ++ "]]"
partial def defaultInlines (ctx : Ctx) (xs : Array Inline) (start last : Bool) : String := Id.run do
  let mut out := ""
  for i in [0:xs.size] do
    let atStart := if i == 0 then start else isBreak xs[i - 1]!
    let atEnd := if i + 1 == xs.size then last else isBreak xs[i + 1]!
    out := out ++ defaultInline ctx xs[i]! atStart atEnd (linkAt xs (i + 1))
  return out
partial def linkAt (xs : Array Inline) (i : Nat) : Bool :=
  match xs[i]? with
  | some (.link ..) => true
  | _ => false
partial def isBreak : Inline → Bool
  | .softBreak | .hardBreak => true
  | _ => false
end

def defaultDelims : Inline → Array String
  | .emphasis _ => #["*", "*"]
  | .strong _ => #["**", "**"]
  | .strike _ => #["~~", "~~"]
  | .link url title _ => #["[", "]" ++ destination url title]
  | .image url title _ => #["![", "]" ++ destination url title]
  | _ => #[]

/-! ### Parsing inline content -/

/-- A parsed inline node with the exact text it was read from. -/
inductive PNode where
  | leaf (value : Inline) (source : String)
  /-- Text, as pieces of its value with the source each was read from. -/
  | text (segments : Array (String × String))
  | wrap (value : Inline) (opener closer : String) (children : Array PNode)
  deriving Inhabited

inductive Piece where
  | node (n : PNode)
  | text (value source : String)
  | delim (c : Char) (count : Nat) (canOpen canClose : Bool)
  deriving Inhabited

/-- Resolve backslash escapes and entities, as in link destinations and titles. -/
def unescape (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\\' && (cs[i + 1]?.map isPunct) == some true then
      out := out.push cs[i + 1]!
      i := i + 2
    else if c == '&' && entityLike cs i then
      let j := (cs.extract i cs.size).findIdx? (· == ';') |>.getD 0
      out := out ++ Markdown.decodeEntity (slice cs i (i + j + 1))
      i := i + j + 1
    else
      out := out.push c
      i := i + 1
  return out

/-- The end of the code span or backtick run that starts at `i`. -/
private def codeEnd (cs : Array Char) (i hi : Nat) : Option Nat := Id.run do
  let n := runAt cs i '`'
  let mut j := i + n
  while j < hi do
    if cs[j]! == '`' then
      let m := runAt cs j '`'
      if m == n then return some (j + m)
      j := j + m
    else j := j + 1
  return none

/-- The `]` that closes the bracket at `i`. -/
private def closeBracket (cs : Array Char) (i hi : Nat) : Option Nat := Id.run do
  let mut depth := 0
  let mut j := i
  while j < hi do
    let c := cs[j]!
    if c == '\\' then j := j + 2
    else if c == '`' then
      match codeEnd cs j hi with
      | some e => j := e
      | none => j := j + runAt cs j '`'
    else if c == '[' then
      depth := depth + 1
      j := j + 1
    else if c == ']' then
      if depth == 1 then return some j
      depth := depth - 1
      j := j + 1
    else j := j + 1
  return none

/-- A link's `(destination "title")` starting at `p`: the destination, the title, and where it ends. -/
private def linkTail (cs : Array Char) (p hi : Nat) : Option (String × String × Nat) := Id.run do
  if cs[p]? != some '(' then return none
  let mut q := p + 1
  let skip := fun (q : Nat) => Id.run do
    let mut q := q
    while q < hi && (cs[q]! == ' ' || cs[q]! == '\t' || cs[q]! == '\n') do q := q + 1
    return q
  q := skip q
  let mut dest := ""
  if cs[q]? == some '<' then
    let mut r := q + 1
    while r < hi && cs[r]! != '>' && cs[r]! != '\n' && cs[r]! != '<' do
      r := if cs[r]! == '\\' then r + 2 else r + 1
    if cs[r]? != some '>' then return none
    dest := slice cs (q + 1) r
    q := r + 1
  else
    let mut r := q
    let mut depth := 0
    while r < hi && !isWs cs[r]! && cs[r]!.toNat > 31 && !(cs[r]! == ')' && depth == 0) do
      if cs[r]! == '\\' then r := r + 2
      else
        if cs[r]! == '(' then depth := depth + 1
        if cs[r]! == ')' then depth := depth - 1
        r := r + 1
    if depth != 0 then return none
    dest := slice cs q r
    q := r
  let afterDest := q
  q := skip q
  let mut title := ""
  if q > afterDest && q < hi && (cs[q]! == '"' || cs[q]! == '\'' || cs[q]! == '(') then
    let close := if cs[q]! == '(' then ')' else cs[q]!
    let mut r := q + 1
    while r < hi && cs[r]! != close do
      r := if cs[r]! == '\\' then r + 2 else r + 1
    if r ≥ hi then return none
    title := slice cs (q + 1) r
    q := skip (r + 1)
  if cs[q]? != some ')' then return none
  return some (unescape dest, unescape title, q + 1)

/-- An autolink `<scheme:…>` or `<name@domain>` at `i`: its address, its text and where it ends. -/
def autolink (cs : Array Char) (i hi : Nat) : Option (String × String × Nat) := Id.run do
  let mut j := i + 1
  while j < hi && cs[j]! != '>' && cs[j]! != '<' && !isWs cs[j]! do j := j + 1
  if cs[j]? != some '>' || j ≥ hi then return none
  let inner := slice cs (i + 1) j
  match inner.splitOn ":" with
  | scheme :: _ :: _ =>
    let ok := scheme.length ≥ 2 && scheme.length ≤ 32 && (scheme.front.isAlpha) &&
      scheme.all fun c => c.isAlphanum || c == '+' || c == '.' || c == '-'
    if ok then return some (inner, inner, j + 1) else return none
  | _ =>
    match inner.splitOn "@" with
    | [user, domain] =>
      if !user.isEmpty && domain.contains '.' && (user ++ domain).toList.all (fun c => c.isAlphanum || ".-_+".toList.contains c)
      then return some ("mailto:" ++ inner, inner, j + 1) else return none
    | _ => return none

/-- A bare web address at `i`, as GitHub links them: its address and where it ends. -/
def bareUrl (cs : Array Char) (i hi : Nat) : Option (String × Nat) := Id.run do
  if i > 0 && !(isWs cs[i - 1]! || "*_~(".contains cs[i - 1]!) then return none
  let word := fun (w : String) => slice cs i (i + w.length) == w
  let some (scheme, start) := if word "https://" then some ("", i + 8) else if word "http://" then some ("", i + 7)
    else if word "www." then some ("http://", i) else none
    | return none
  let mut e := start
  while e < hi && !isWs cs[e]! && cs[e]! != '<' do e := e + 1
  -- Trailing punctuation is not part of the address, nor is an unmatched `)`.
  repeat
    if e > start && "?!.,:*_~'\"".contains cs[e - 1]! then e := e - 1
    else if e > start && cs[e - 1]! == ')' &&
        ((slice cs i e).toList.filter (· == ')')).length > ((slice cs i e).toList.filter (· == '(')).length then
      e := e - 1
    else break
  let domain := String.ofList ((slice cs start e).toList.takeWhile (fun c => c != '/' && c != '?' && c != '#'))
  if !domain.contains '.' || !domain.all (fun c => c.isAlphanum || c == '.' || c == '-' || c == '_') then return none
  return some (scheme ++ slice cs i e, e)

/-- A link reference definition on one line, `[label]: destination "title"`: its label, destination and
title. -/
def refDef (line : String) : Option (String × String × String) := Id.run do
  if leadingSpaces line > 3 then return none
  let cs := (line.trimAsciiStart.toString).toList.toArray
  if cs[0]? != some '[' then return none
  let some j := closeBracket cs 0 cs.size | return none
  let label := slice cs 1 j
  if cs[j + 1]? != some ':' || label.contains '[' || label.length > 999 || normalizeLabel label == "" then return none
  -- The rest reads as a link's tail once it is put in parentheses.
  let rest := (slice cs (j + 2) cs.size).trimAscii.toString
  if rest.isEmpty || rest.startsWith "<>" then return none
  let tail := ("(" ++ rest ++ ")").toList.toArray
  match linkTail tail 0 tail.size with
  | some (url, title, e) => if e == tail.size then return some (normalizeLabel label, url, title) else return none
  | none => return none

/-- The definitions in some lines, the first of each label winning. -/
def refsIn (text : String) : Refs :=
  (text.splitOn "\n").foldl (init := #[]) fun acc line =>
    match refDef line with
    | some (k, u, t) => if acc.any (·.1 == k) then acc else acc.push (k, u, t)
    | none => acc

/-- Text between blocks that may be kept as it is: blank lines and definitions. -/
def keptBetween (t : String) : Bool :=
  t.startsWith "\n" && (t.splitOn "\n").all fun line => isBlank line || (refDef line).isSome

mutual
/-- Read inline content between `lo` and `hi` into pieces, before emphasis is matched. -/
partial def scan (refs : Refs) (cs : Array Char) (lo hi : Nat) (inLink := false) : Array Piece := Id.run do
  let mut out : Array Piece := #[]
  let mut i := lo
  while i < hi do
    let c := cs[i]!
    if c == '\\' then
      if i + 1 < hi && cs[i + 1]! == '\n' then
        let k := i + 2 + runAt cs (i + 2) ' '
        out := out.push (.node (.leaf .hardBreak (slice cs i (min k hi))))
        i := min k hi
      else if i + 1 < hi && isPunct cs[i + 1]! then
        out := out.push (.text cs[i + 1]!.toString (slice cs i (i + 2)))
        i := i + 2
      else
        out := out.push (.text "\\" "\\")
        i := i + 1
    else if c == '`' then
      match codeEnd cs i hi with
      | some e =>
        let n := runAt cs i '`'
        let raw := (slice cs (i + n) (e - n)).replace "\n" " "
        let body := if raw.startsWith " " && raw.endsWith " " && !raw.all (· == ' ') && raw.length ≥ 2 then
            ((raw.drop 1).dropEnd 1).toString else raw
        out := out.push (.node (.leaf (.code body) (slice cs i e)))
        i := e
      | none =>
        let n := runAt cs i '`'
        out := out.push (.text (rep '`' n) (rep '`' n))
        i := i + n
    else if c == '$' then
      let display := cs[i + 1]? == some '$'
      let start := if display then i + 2 else i + 1
      let mut j := start
      let mut found := none
      while j < hi && found.isNone do
        if cs[j]! == '\\' then j := j + 2
        else if cs[j]! == '$' then
          if !display then found := some j
          else if cs[j + 1]? == some '$' then found := some j
          else j := j + 1
        else j := j + 1
      match found with
      | some k =>
        let tex := slice cs start k
        let ok := !tex.isEmpty && (display || (!isWs cs[start]! && !isWs cs[k - 1]!))
        if ok then
          let e := if display then k + 2 else k + 1
          out := out.push (.node (.leaf (.math display "" tex) (slice cs i e)))
          i := e
        else
          out := out.push (.text "$" "$")
          i := i + 1
      | none =>
        out := out.push (.text "$" "$")
        i := i + 1
    else if c == '[' && cs[i + 1]? == some '[' then
      let mut j := i + 2
      while j < hi && cs[j]! != ']' && cs[j]! != '\n' do j := j + 1
      let name := slice cs (i + 2) j
      if cs[j]? == some ']' && cs[j + 1]? == some ']' && Markdown.validName name then
        out := out.push (.node (.leaf (.hole name) (slice cs i (j + 2))))
        i := j + 2
      else
        out := out.push (.text "[" "[")
        i := i + 1
    else if c == '[' || (c == '!' && cs[i + 1]? == some '[') then
      let opener := if c == '!' then 2 else 1
      let inline := (closeBracket cs (i + opener - 1) hi).bind fun j => (linkTail cs (j + 1) hi).map (j, ·)
      -- Otherwise a reference: `[text][label]`, `[text][]` or `[text]`, to a label the document defines.
      let reference := if inline.isSome then none else (closeBracket cs (i + opener - 1) hi).bind fun j =>
        let text := slice cs (i + opener) j
        let full := if cs[j + 1]? == some '[' then (closeBracket cs (j + 1) hi).map fun k => (slice cs (j + 2) k, k + 1) else none
        match full with
        | some (label, e) =>
          let label := if label.isEmpty then text else label
          (refs.find label).map fun (url, title) => (j, url, title, e)
        | none => if text.contains '[' then none else (refs.find text).map fun (url, title) => (j, url, title, j + 1)
      match inline <|> reference with
      | some (j, url, title, e) =>
        -- A link's text cannot hold another link, so bare addresses in it stay text.
        let children := finishPieces (process (scan refs cs (i + opener) j (inLink || c == '[')))
        let value := if c == '!' then Inline.image url title (children.map nodeValue)
          else .link url title (children.map nodeValue)
        out := out.push (.node (.wrap value (slice cs i (i + opener)) (slice cs j e) children))
        i := e
      | none =>
        out := out.push (.text (slice cs i (i + opener)) (slice cs i (i + opener)))
        i := i + opener
    else if c == '<' && (autolink cs i hi).isSome then
      let (url, shown, e) := (autolink cs i hi).get!
      out := out.push (.node (.wrap (.link url "" #[.text shown]) "<" ">" #[.text #[(shown, shown)]]))
      i := e
    else if !inLink && (c == 'h' || c == 'w') && (bareUrl cs i hi).isSome then
      let (url, e) := (bareUrl cs i hi).get!
      let shown := slice cs i e
      out := out.push (.node (.wrap (.link url "" #[.text shown]) "" "" #[.text #[(shown, shown)]]))
      i := e
    else if c == '&' && entityLike cs i then
      let j := (cs.extract i hi).findIdx? (· == ';') |>.getD 0
      let src := slice cs i (i + j + 1)
      out := out.push (.text (Markdown.decodeEntity src) src)
      i := i + j + 1
    else if c == '*' || c == '_' || c == '~' then
      let n := runAt cs i c
      let before := if i == 0 then ' ' else cs[i - 1]!
      let after := cs[i + n]?.getD ' '
      let left := !isWs after && (!isPunct after || isWs before || isPunct before)
      let right := !isWs before && (!isPunct before || isWs after || isPunct after)
      let (canOpen, canClose) :=
        if c == '_' then (left && (!right || isPunct before), right && (!left || isPunct after))
        else (left, right)
      if c == '~' && n > 2 then out := out.push (.text (rep c n) (rep c n))
      else out := out.push (.delim c n canOpen canClose)
      i := i + n
    else if c == ' ' || c == '\n' then
      let m := runAt cs i ' '
      if cs[i + m]? == some '\n' && i + m < hi then
        let k := i + m + 1 + runAt cs (i + m + 1) ' '
        let value := if m ≥ 2 then Inline.hardBreak else .softBreak
        out := out.push (.node (.leaf value (slice cs i (min k hi))))
        i := min k hi
      else if c == '\n' then
        let k := i + 1 + runAt cs (i + 1) ' '
        out := out.push (.node (.leaf .softBreak (slice cs i (min k hi))))
        i := min k hi
      else
        out := out.push (.text (spaces m) (spaces m))
        i := i + m
    else
      out := out.push (.text c.toString c.toString)
      i := i + 1
  return out

/-- Match emphasis delimiters, as CommonMark's "process emphasis" does. -/
partial def process (items : Array Piece) : Array Piece := Id.run do
  let mut xs := items
  let mut i := 0
  while i < xs.size do
    match xs[i]! with
    | .delim c n co true =>
      let mut found : Option Nat := none
      let mut j := i
      while j > 0 && found.isNone do
        j := j - 1
        match xs[j]! with
        | .delim c' n' true cl' =>
          let three := (cl' || co) && (n + n') % 3 == 0 && !(n % 3 == 0 && n' % 3 == 0)
          let tilde := c != '~' || n == n'
          if c' == c && !three && tilde then found := some j
        | _ => pure ()
      match found with
      | some o =>
        let .delim _ n' o' cl' := xs[o]! | i := i + 1
        let use := if c == '~' then n else if n ≥ 2 && n' ≥ 2 then 2 else 1
        let inner := finishPieces (xs.extract (o + 1) i)
        let values := inner.map nodeValue
        let value := if c == '~' then Inline.strike values else if use == 2 then .strong values else .emphasis values
        let mark := rep c use
        let left := if n' > use then #[Piece.delim c (n' - use) o' cl'] else #[]
        let right := if n > use then #[Piece.delim c (n - use) co true] else #[]
        let node := Piece.node (.wrap value mark mark inner)
        xs := xs.extract 0 o ++ left ++ #[node] ++ right ++ xs.extract (i + 1) xs.size
        i := o + left.size + 1
      | none => i := i + 1
    | _ => i := i + 1
  return xs

/-- Turn pieces into nodes. Unmatched delimiters become text, and neighbouring text is joined. -/
partial def finishPieces (pieces : Array Piece) : Array PNode := Id.run do
  let mut out : Array PNode := #[]
  let mut text : Array (String × String) := #[]
  for p in pieces do
    let piece : Option (String × String) := match p with
      | .text v s => some (v, s)
      | .delim c n _ _ => some (rep c n, rep c n)
      | .node _ => none
    match piece, p with
    | some (v, s), _ => text := text.push (v, s)
    | none, .node n =>
      if !text.isEmpty then out := out.push (.text text)
      text := #[]
      out := out.push n
    | none, _ => pure ()
  if !text.isEmpty then out := out.push (.text text)
  return out

partial def nodeValue : PNode → Inline
  | .leaf v _ => v
  | .text segs => .text (String.join (segs.toList.map (·.1)))
  | .wrap v _ _ _ => v
end

/-- Layouts for parsed nodes. A node spelled the default way in its place gets `dflt`. -/
partial def layoutsOf (ctx : Ctx) (nodes : Array PNode) (start last : Bool) : Array Layout := Id.run do
  let values := nodes.map nodeValue
  let mut out := #[]
  for i in [0:nodes.size] do
    let atStart := if i == 0 then start else isBreak values[i - 1]!
    let atEnd := if i + 1 == nodes.size then last else isBreak values[i + 1]!
    out := out.push <| match nodes[i]! with
      | .leaf v src => if defaultInline ctx v atStart atEnd (linkAt values (i + 1)) == src then .dflt else .node #[src] #[]
      | .text segs => Id.run do
        let value := String.join (segs.toList.map (·.1))
        let pieces := escapePieces ctx value atStart atEnd (linkAt values (i + 1))
        let mut spellings : Array Spelling := #[]
        let mut pos := 0
        for (v, src) in segs do
          let n := v.length
          if String.join (pieces.extract pos (pos + n)).toList != src then
            spellings := match spellings.back? with
              | some sp => if sp.start + sp.length == pos then spellings.pop.push { sp with length := sp.length + n, source := sp.source ++ src }
                else spellings.push ⟨pos, n, src⟩
              | none => spellings.push ⟨pos, n, src⟩
          pos := pos + n
        return if spellings.isEmpty then .dflt else .spell spellings
      | .wrap v o c children =>
        -- An autolink's text is written as it is, so it needs no layout of its own.
        if o == "<" || o == "" then Layout.node #[o, c] #[]
        else Layout.mk #[o, c] (defaultDelims v) (layoutsOf ctx children false false)
  return out

def parseInlines (ctx : Ctx) (s : String) (start last : Bool) : Array Inline × Array Layout :=
  let cs := s.toList.toArray
  let nodes := finishPieces (process (scan ctx.refs cs 0 cs.size ctx.inLink))
  (nodes.map nodeValue, layoutsOf ctx nodes start last)

/-! ### Printing inline content with a layout -/

private def delimsFit (refs : Refs) : Inline → String → String → Bool
  | .emphasis _, o, c => o == c && (o == "*" || o == "_")
  | .strong _, o, c => o == c && (o == "**" || o == "__")
  | .strike _, o, c => o == c && (o == "~~" || o == "~")
  | .link url "" #[.text shown], "<", ">" =>
    !shown.any (fun c => isWs c || c == '<' || c == '>') && (url == shown || url == "mailto:" ++ shown)
  | .link url "" #[.text shown], "", "" =>
    let cs := shown.toList.toArray
    bareUrl cs 0 cs.size == some (url, cs.size)
  | .link url title xs, o, c => o == "[" && (fitsTail url title c || fitsRef url title xs c)
  | .image url title xs, o, c => o == "![" && (fitsTail url title c || fitsRef url title xs c)
  | _, _, _ => false
where
  fitsTail (url title c : String) : Bool :=
    let cs := c.toList.toArray
    cs[0]? == some ']' && (linkTail cs 1 cs.size == some (url, title, cs.size))
  /-- `]`, `][]` or `][label]`, for a label that still names this destination and title. -/
  fitsRef (url title : String) (xs : Array Inline) (c : String) : Bool :=
    let label := if c == "]" || c == "][]" then String.join (xs.toList.map Inline.plain)
      else if c.startsWith "][" && c.endsWith "]" then ((c.drop 2).dropEnd 1).toString else ""
    !label.contains ']' && refs.find label == some (url, title)

mutual
/-- Print inline content, using each part of the layout that still spells the same value. -/
partial def printInline (ctx : Ctx) (x : Inline) (l : Layout) (start last : Bool) (beforeLink := false) :
    String :=
  match x, l with
  | _, .dflt => defaultInline ctx x start last beforeLink
  | .emphasis xs, .node ts cs | .strong xs, .node ts cs | .strike xs, .node ts cs
  | .link _ _ xs, .node ts cs | .image _ _ xs, .node ts cs =>
    let o := ts.getD 0 ""
    let c := ts.getD 1 ""
    if delimsFit ctx.refs x o c && (o == "<" || o == "") then
      o ++ String.join (xs.toList.map Inline.plain) ++ c
    else
    let (o, c) := if delimsFit ctx.refs x o c then (o, c) else ((defaultDelims x)[0]!, (defaultDelims x)[1]!)
    let inner := match x with | .link .. => { ctx with inLink := true } | _ => ctx
    o ++ printInlines inner xs cs false false ++ c
  | .text v, .spell sps =>
    -- Spellings are used only if the text still reads as this value.
    let pieces := sps.foldl (init := escapePieces ctx v start last beforeLink) fun ps sp =>
      if sp.start + sp.length ≤ ps.size && sp.length > 0 then
        (ps.extract 0 sp.start).push sp.source ++ Array.replicate (sp.length - 1) "" ++ ps.extract (sp.start + sp.length) ps.size
      else ps
    let src := String.join pieces.toList
    if (parseInlines ctx src start last).1 == #[x] then src else defaultInline ctx x start last beforeLink
  | _, .spell _ => defaultInline ctx x start last beforeLink
  | _, .node ts _ =>
    -- A leaf's spelling is used only if it still reads as this value.
    let src := ts.getD 0 ""
    if (parseInlines ctx src start last).1 == #[x] then src else defaultInline ctx x start last beforeLink
/-- Print inline content with its layout. If the parts no longer fit together, print it the default way. -/
partial def printInlines (ctx : Ctx) (xs : Array Inline) (ls : Array Layout) (start last : Bool) : String :=
  let out := printEach ctx xs ls start last
  if ls.isEmpty || (parseInlines ctx out start last).1 == xs then out else defaultInlines ctx xs start last
partial def printEach (ctx : Ctx) (xs : Array Inline) (ls : Array Layout) (start last : Bool) : String :=
  Id.run do
    let mut out := ""
    for i in [0:xs.size] do
      let atStart := if i == 0 then start else isBreak xs[i - 1]!
      let atEnd := if i + 1 == xs.size then last else isBreak xs[i + 1]!
      out := out ++ printInline ctx xs[i]! (ls.getD i .dflt) atStart atEnd (linkAt xs (i + 1))
    return out
end

/-! ### Blocks -/

def fenceOf (body info : String) : String :=
  let c := if info.contains '`' then '~' else '`'
  let (longest, _) := body.foldl (init := (0, 0)) fun (longest, run) ch =>
    if ch == c then (max longest (run + 1), run + 1) else if ch == '\n' then (longest, 0) else (longest, run)
  rep c (max 3 (longest + 1))

def isThematic (line : String) : Bool :=
  let t := line.toList.filter (· != ' ')
  leadingSpaces line < 4 && t.length ≥ 3 &&
    (t.all (· == '-') || t.all (· == '*') || t.all (· == '_'))

/-- `#`s at the start of a heading line: the level, if this is a heading. -/
def atxLevel (line : String) : Option Nat :=
  let n := (line.toList.takeWhile (· == '#')).length
  if n ≥ 1 && n ≤ 6 && (line.length == n || line.toList[n]? == some ' ') then some n else none

/-- A fence that opens a code block: its character, its length and its info text. -/
def fenceOpen (line : String) : Option (Char × Nat × String) :=
  let cs := line.toList.toArray
  match cs[0]? with
  | some c =>
    if c != '`' && c != '~' then none else
    let n := runAt cs 0 c
    let info := slice cs n cs.size
    if n < 3 || (c == '`' && info.contains '`') then none else some (c, n, info)
  | none => none

def fenceCloses (c : Char) (n : Nat) (line : String) : Bool :=
  let m := (line.toList.takeWhile (· == c)).length
  m ≥ n && (line.toList.drop m).all (· == ' ')

/-- A list item marker: the marker with its spaces, whether it is ordered with its number and
delimiter, and the rest of the line. -/
def listMarker (line : String) : Option (String × Option (Nat × Char) × Char × String) :=
  let cs := line.toList.toArray
  -- A marker may be indented by up to three spaces; the indent is part of the marker.
  let ind := runAt cs 0 ' '
  if ind > 3 then none else
  let (len, ordered, ch) : Nat × Option (Nat × Char) × Char :=
    match cs[ind]? with
    | some '-' | some '+' | some '*' => (1, none, cs[ind]!)
    | _ =>
      let d := ((cs.toList.drop ind).takeWhile Char.isDigit).length
      if d ≥ 1 && d ≤ 9 && (cs[ind + d]? == some '.' || cs[ind + d]? == some ')') then
        (d + 1, some ((slice cs ind (ind + d)).toNat!, cs[ind + d]!), cs[ind + d]!)
      else (0, none, ' ')
  if len == 0 then none else
  let len := ind + len
  let sp := runAt cs len ' '
  if sp == 0 || sp > 4 || len + sp ≥ cs.size then none else
  some (slice cs 0 (len + sp), ordered, ch, slice cs (len + sp) cs.size)

def isTableSep (line : String) : Bool :=
  let cells := (line.trimAscii.toString.dropPrefix "|").toString.dropSuffix "|" |>.toString.splitOn "|"
  line.contains '-' && cells.all fun c =>
    let t := c.trimAscii.toString
    let core := (t.dropPrefix ":").toString.dropSuffix ":" |>.toString
    !core.isEmpty && core.all (· == '-')

/-- Lines that end a paragraph without a blank line. -/
def interrupts (line : String) : Bool :=
  (fenceOpen line).isSome || (atxLevel line).isSome || isThematic line || line.startsWith ">" ||
    match listMarker line with
    | some (_, none, _, _) => true
    | some (_, some (1, _), _, _) => true
    | _ => false

/-- Split a table row into its cells, with the text between them. -/
def splitRow (line : String) : Array String × Array String := Id.run do
  let cs := line.toList.toArray
  let mut cuts : Array Nat := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' then i := i + 2
    else
      if cs[i]! == '|' then cuts := cuts.push i
      i := i + 1
  let lead := cs[0]? == some '|'
  let trail := cs.size > 0 && cs[cs.size - 1]! == '|' && cuts.size > (if lead then 1 else 0)
  -- Cell `k` lies between boundary `k` and boundary `k + 1`; a missing outer pipe is a boundary too.
  let boundaries : Array Int := (if lead then #[] else #[-1]) ++ cuts.map (Int.ofNat ·) ++
    (if trail then #[] else #[Int.ofNat cs.size])
  let bounds := (boundaries.extract 0 (boundaries.size - 1)).map fun b => (b + 1).toNat
  let ends := (boundaries.extract 1 boundaries.size).map (·.toNat)
  -- Each cell's text without its outer spaces, and the pieces between cells.
  let mut cells : Array String := #[]
  let mut pieces : Array String := #[]
  let mut prevEnd := 0
  for k in [0:min bounds.size ends.size] do
    let a := bounds[k]!
    let b := ends[k]!
    if a > b then continue
    let raw := slice cs a b
    let l := (raw.toList.takeWhile (· == ' ')).length
    let r := if l == raw.length then 0 else (raw.toList.reverse.takeWhile (· == ' ')).length
    pieces := pieces.push (slice cs prevEnd (a + l))
    cells := cells.push (slice cs (a + l) (b - r))
    prevEnd := b - r
  pieces := pieces.push (slice cs prevEnd cs.size)
  return (cells, pieces)

def defaultRowPieces (n : Nat) : Array String :=
  if n == 0 then #["|"] else #["| "] ++ Array.replicate (n - 1) " | " ++ #[" |"]

/-- Put a prefix before each line, as list items and quotes do. -/
def prefixLines (text : String) (prefixes : Nat → String → String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").zipIdx.map fun (line, i) => prefixes i line ++ line)

def diagramInfo (variation : String) : String :=
  if variation.isEmpty then "penrose" else "penrose variation=" ++ variation

/-- A fenced block's info text and body, if the block prints as a fence. -/
def fenced : Block → Option (String × String)
  | .code info body => some (info, body)
  | .diagram "" "" substance variation => some (diagramInfo variation, substance)
  | .define (.macros s) => some ("latex-macros", s)
  | .define (.domain s) => some ("penrose-domain", s)
  | .define (.style s) => some ("penrose-style", s)
  | .dataset name columns rows => some ("dataset name=" ++ name, Data.datasetBody columns rows)
  | .chart kind dataset x y title => some ("chart", Data.chartBody kind dataset x y title)
  | .include url => some ("include", Data.includeBody url)
  | _ => none

def defaultBullet := "- "

def itemMarker (ordered : Option Nat) (i : Nat) : String :=
  match ordered with
  | some start => toString (start + i) ++ ". "
  | none => defaultBullet

def taskBox : Option Bool → String
  | none => ""
  | some true => "[x] "
  | some false => "[ ] "

def taskFits (checked : Option Bool) (tok : String) : Bool :=
  match checked with
  | none => tok.isEmpty
  | some true => tok.startsWith "[x]" || tok.startsWith "[X]"
  | some false => tok.startsWith "[ ]"

mutual
/-- Print one block. `none` means this block cannot be written as Markdown. -/
partial def printBlock (refs : Refs) (b : Block) (l : Layout) : Option String :=
  match b with
  | .paragraph xs =>
    some (l.tok 0 "" ++ printInlines { refs } xs (childrenOf l) true true ++ l.tok 1 "")
  | .heading level xs =>
    if level == 0 || level > 6 then none else
    let under := l.tok 2 ""
    let underChar := if level == 1 then '=' else '-'
    if level ≤ 2 && !under.trimAscii.isEmpty && under.trimAsciiEnd.toString.all (· == underChar) then
      -- A heading underlined with `=` or `-`.
      some (printInlines { refs } xs (childrenOf l) true true ++ "\n" ++ under)
    else
    let opener := l.tok 0 (rep '#' level ++ " ")
    let opener := if atxLevel opener == some level then opener else rep '#' level ++ " "
    some (opener ++ printInlines { refs } xs (childrenOf l) false true ++ l.tok 1 "")
  | .rule => let t := l.tok 0 "---"; some (if isThematic t then t else "---")
  | .hole name => some ("[[" ++ name ++ "]]")
  | .raw s => some s
  | .quote xs => do
    let inner ← printDoc refs xs (l.child 0) "\n\n" false
    some (prefixLines inner fun i line =>
      let d := if isBlank line then ">" else "> "
      let t := l.tok i d
      if (t.startsWith ">" && t.all (fun c => c == '>' || c == ' ')) || (t.isEmpty && !isBlank line) then t else d)
  | .list start tight items => do
    let sep := if tight then "\n" else "\n\n"
    let mut out := ""
    for (item, i) in items.zipIdx do
      let il := l.child i
      let d := itemMarker start i
      let marker := il.tok 0 d
      let marker := match listMarker (marker ++ "x"), start with
        | some (_, none, _, _), none => if i == 0 || marker.take 1 == (out.take 1) then marker else d
        | some (_, some (n, _), _, _), some s => if i > 0 || n == s then marker else d
        | _, _ => d
      let task := il.tok 1 (taskBox item.checked)
      let task := if taskFits item.checked task then task else taskBox item.checked
      let inner ← printDoc refs item.blocks (il.child 0) sep false
      let width := marker.length
      let text := prefixLines inner fun k line =>
        if k == 0 then marker ++ task
        else il.tok (k + 1) (if isBlank line then "" else spaces width)
      out := out ++ (if i == 0 then "" else l.tok (items.size + i) sep) ++ text
    some out
  | .table head rows => do
    let n := head.size
    let row := fun (cells : Array (Array Inline)) (rl : Layout) => Id.run do
      let pieces := defaultRowPieces cells.size
      let mut out := rl.tok 0 pieces[0]!
      for (cell, k) in cells.zipIdx do
        out := out ++ printInlines { table := true, refs } cell (childrenOf (rl.child k)) false false ++
          rl.tok (k + 1) pieces[k + 1]!
      return out
    let sepDefault := String.join ((defaultRowPieces n).toList.zipIdx.map fun (p, k) =>
      p ++ (if k < n then "---" else ""))
    let sep := l.tok 0 sepDefault
    let sep := if isTableSep sep && (splitRow sep).1.size == n then sep else sepDefault
    let lines := #[row head (l.child 0), sep] ++ rows.zipIdx.map fun (r, k) => row r (l.child (k + 1))
    some (String.intercalate "\n" lines.toList)
  | .code "" body =>
    if l.tok 3 "" == "indented" && !body.isEmpty && body.endsWith "\n" then
      some (prefixLines (body.dropEnd 1).toString fun _ line => if line.isEmpty then "" else "    ")
    else printFence refs (.code "" body) l
  | b => printFence refs b l

partial def printFence (refs : Refs) (b : Block) (l : Layout) : Option String := do
    let (info, body) ← fenced b
    -- A dataset's or chart's own spelling, if it still reads as this block.
    let spelled := l.tok 4 ""
    let body := if !spelled.isEmpty && Data.fenced info spelled == some b then spelled else body
    let d := fenceOf body info
    let o := l.tok 0 d
    let c := l.tok 2 d
    let ok := (fenceOpen (o ++ info)).isSome && o.all (· == o.front) && fenceCloses o.front o.length c
    let (o, c) := if ok then (o, c) else (d, d)
    let body := if body.isEmpty || body.endsWith "\n" then body else body ++ "\n"
    some (o ++ l.tok 1 "" ++ info ++ "\n" ++ body ++ c)

/-- Print blocks: the text before them, the separators between them and the text after them. -/
partial def printDoc (refs : Refs) (bs : Array Block) (l : Layout) (sep : String) (final : Bool) : Option String := do
  if bs.isEmpty then return l.tok 0 "" ++ l.tok 1 ""
  let mut out := l.tok 0 ""
  for (b, i) in bs.zipIdx do
    if i > 0 then
      let t := l.tok (i + 1) sep
      out := out ++ (if keptBetween t then t else sep)
    out := out ++ (← printBlock refs b (l.child i))
  return out ++ l.tok 1 (if final then "\n" else "")

partial def childrenOf : Layout → Array Layout
  | .node _ cs => cs
  | _ => #[]
end

/-! ### Parsing blocks -/

structure Parsed where
  block : Block
  layout : Layout
  /-- The lines it was read from: `lo` to `hi`, not including `hi`. -/
  lo : Nat
  hi : Nat
  deriving Inhabited

/-- The line after a paragraph that ends at `j`, if it would continue the paragraph lazily. -/
def lazyAfter (lines : Array String) (j : Nat) : Bool :=
  match lines[j]? with
  | some line => !isBlank line && !interrupts line && (listMarker line).isNone
  | none => false

/-- The first blank line from `j`, or the end. -/
def nextBlank (lines : Array String) (j : Nat) : Nat := Id.run do
  let mut k := j
  while k < lines.size && !isBlank lines[k]! do k := k + 1
  return k

mutual
partial def parseBlockAt (refs : Refs) (lines : Array String) (i : Nat) : Parsed := Id.run do
  let line := lines[i]!
  let raw := fun (hi : Nat) => Parsed.mk (.raw (String.intercalate "\n" (lines.extract i hi).toList)) .dflt i hi
  if let some (c, n, info) := fenceOpen line then
    let close := (List.range (lines.size - i - 1)).find? fun k => fenceCloses c n lines[i + 1 + k]!
    match close with
    | none => return raw lines.size
    | some k =>
      let e := i + 1 + k
      let body := String.join ((lines.extract (i + 1) e).toList.map (· ++ "\n"))
      let trimmed := info.trimAsciiStart.toString
      let gap := (info.take (info.length - trimmed.length)).toString
      let info := trimmed.trimAsciiEnd.toString
      let block := match (info.splitOn " ").head? with
        | some "penrose" =>
          let variation := (((info.splitOn " ").drop 1).filterMap fun w => match w.splitOn "=" with
            | ["variation", v] => some v
            | _ => none).head?.getD ""
          Block.diagram "" "" body variation
        | some "latex-macros" => .define (.macros body)
        | some "penrose-domain" => .define (.domain body)
        | some "penrose-style" => .define (.style body)
        | some "dataset" | some "chart" | some "include" => (Data.fenced info body).getD (.code info body)
        | _ => .code info body
      let d := fenceOf body info
      -- CSV and chart settings can be spelled several ways; keep the spelling if it is not the default.
      let spelled := match block with
        | .dataset .. | .chart .. | .include .. => if (fenced block).map (·.2) == some body then "" else body
        | _ => ""
      let layout := if spelled.isEmpty then Layout.mk #[rep c n, gap, lines[e]!] #[d, "", d] #[]
        else Layout.node #[rep c n, gap, lines[e]!, "", spelled] #[]
      return checked refs lines i (e + 1) ⟨block, layout, i, e + 1⟩
  else if let some level := atxLevel line then
    let rest := (line.drop level).toString
    let afterSpace := rest.trimAsciiStart.toString
    let openLen := level + (rest.length - afterSpace.length)
    -- An optional closing run of `#`s.
    let content := afterSpace.trimAsciiEnd.toString
    let withoutClose := String.ofList (content.toList.reverse.dropWhile (· == (Char.ofNat 35))).reverse
    let (content, closer) :=
      if withoutClose.length < content.length && (withoutClose.isEmpty || withoutClose.endsWith " ") then
        let c := withoutClose.trimAsciiEnd.toString
        (c, (line.drop (openLen + c.length)).toString)
      else (content, (line.drop (openLen + content.length)).toString)
    let (xs, ls) := parseInlines { refs } content false true
    let layout := Layout.mk #[(line.take openLen).toString, closer] #[rep '#' level ++ " ", ""] ls
    return checked refs lines i (i + 1) ⟨.heading level xs, layout, i, i + 1⟩
  else if isThematic line then
    return checked refs lines i (i + 1) ⟨.rule, Layout.mk #[line] #["---"] #[], i, i + 1⟩
  else if line.startsWith ">" then
    -- A line without `>` that continues a paragraph belongs to the quote too.
    let mut j := i
    while j < lines.size && (lines[j]!.startsWith ">" ||
        (lazyAfter lines j && !isBlank ((lines[j - 1]!.dropWhile (· == '>')).toString))) do
      j := j + 1
    let prefixes := (lines.extract i j).map fun l =>
      if l.startsWith "> " then "> " else if l.startsWith ">" then ">" else ""
    let inner := (lines.extract i j).zipIdx.map fun (l, k) => (l.drop prefixes[k]!.length).toString
    let (bs, dl) := parseDoc refs inner false
    let defaults := (inner.map fun l => if isBlank l then ">" else "> ")
    return checked refs lines i j ⟨.quote bs, Layout.mk prefixes defaults #[dl], i, j⟩
  else if let some (marker, ordered, ch, _) := listMarker line then
    return parseList refs lines i marker ordered ch
  else if line.contains '|' && i + 1 < lines.size && isTableSep lines[i + 1]! then
    let (head, headPieces) := splitRow line
    let sep := lines[i + 1]!
    if (splitRow sep).1.size != head.size then return raw (nextBlank lines i)
    let mut j := i + 2
    while j < lines.size && !isBlank lines[j]! && !interrupts lines[j]! do j := j + 1
    -- Every row has the header's number of cells: extra cells are dropped, with their text kept in the
    -- last piece of the layout, and missing cells are empty, printed as nothing.
    let n := head.size
    let rowOf := fun (cells : Array String) (pieces : Array String) => Id.run do
      let m := cells.size
      let (cells, pieces) : Array String × Array String :=
        if m > n then
          let rest := String.join ((List.range (m - n)).map fun k => pieces[n + k]! ++ cells[n + k]!) ++ pieces[m]!
          (cells.extract 0 n, pieces.extract 0 n ++ #[rest])
        else if m < n then
          (cells ++ Array.replicate (n - m) "", pieces.extract 0 m ++ Array.replicate (n - m) "" ++ #[pieces[m]!])
        else (cells, pieces)
      let parsed : Array (Array Inline × Array Layout) := cells.map fun c => parseInlines { table := true, refs } c false false
      return ((parsed.map (·.1) : Array (Array Inline)), Layout.mk pieces (defaultRowPieces n)
        (parsed.map fun (_, ls) => Layout.mk #[] #[] ls))
    let (hv, hl) := rowOf head headPieces
    let rows := (lines.extract (i + 2) j).map fun l => let (c, p) := splitRow l; rowOf c p
    let sepDefault := String.join ((defaultRowPieces head.size).toList.zipIdx.map fun (p, k) =>
      p ++ (if k < head.size then "---" else ""))
    let layout := Layout.mk #[sep] #[sepDefault] (#[hl] ++ rows.map (·.2))
    return checked refs lines i j ⟨.table hv (rows.map (·.1)), layout, i, j⟩
  else if leadingSpaces line ≥ 4 then
    let mut j := i
    while j < lines.size && (isBlank lines[j]! || leadingSpaces lines[j]! ≥ 4) do j := j + 1
    while j > i + 1 && isBlank lines[j - 1]! do j := j - 1
    let body := String.join ((lines.extract i j).toList.map fun l => (l.drop 4).toString ++ "\n")
    let d := fenceOf body ""
    return checked refs lines i j ⟨.code "" body, .node #[d, "", d, "indented"] #[], i, j⟩
  else if line.startsWith "[" && (line.splitOn "]:").length > 1 then
    return raw (nextBlank lines i)
  else
    -- A paragraph, up to a blank line or a line that starts another block.
    let mut j := i + 1
    let mut setext := false
    while j < lines.size && !isBlank lines[j]! && !setext do
      let t := lines[j]!.trimAscii.toString
      if leadingSpaces lines[j]! < 4 && (t.all (· == '=') || t.all (· == '-')) then setext := true
      else if interrupts lines[j]! then break
      else j := j + 1
    -- `---` under a paragraph is a heading, not a rule.
    if setext then
      let under := lines[j]!
      let level := if under.trimAscii.toString.front == '=' then 1 else 2
      let content := String.intercalate "\n" (lines.extract i j).toList
      let (xs, ls) := parseInlines { refs } content true true
      let layout := Layout.node #["", "", under] ls
      return checked refs lines i (j + 1) ⟨.heading level xs, layout, i, j + 1⟩
    else
      let text := String.intercalate "\n" (lines.extract i j).toList
      if text.trimAscii.toString == "" then return raw j
      let lead := (text.toList.takeWhile (· == ' ')).length
      let trail := (text.toList.reverse.takeWhile (fun c => c == ' ' || c == '\t')).length
      let body := ((text.drop lead).dropEnd trail).toString
      let (xs, ls) := parseInlines { refs } body true true
      let block := match xs with
        | #[.hole n] => Block.hole n
        | _ => .paragraph xs
      let layout := match block with
        | .hole _ => .dflt
        | _ => Layout.mk #[spaces lead, (text.drop (text.length - trail)).toString] #["", ""] ls
      return checked refs lines i j ⟨block, layout, i, j⟩

partial def parseList (refs : Refs) (lines : Array String) (i : Nat) (_marker0 : String)
    (ordered0 : Option (Nat × Char)) (ch : Char) : Parsed := Id.run do
  let mut items : Array (Item Block) := #[]
  let mut itemLayouts : Array Layout := #[]
  let mut seps : Array String := #[]
  let mut tight := true
  let mut j := i
  let mut last := i
  repeat
    let some (marker, ordered, c, first) := listMarker lines[j]! | break
    if c != ch || ordered.isSome != ordered0.isSome then break
    let width := marker.length
    -- The item's lines: indented continuation lines and blank lines.
    let mut k := j + 1
    while k < lines.size && (isBlank lines[k]! || leadingSpaces lines[k]! ≥ width ||
        (lazyAfter lines k && !isBlank lines[k - 1]!)) do k := k + 1
    let mut e := k
    while e > j + 1 && isBlank lines[e - 1]! do e := e - 1
    let (task, firstText) :=
      if first.startsWith "[ ] " || first.startsWith "[x] " || first.startsWith "[X] " then
        let afterBox := (first.drop 3).toString
        let sp := (afterBox.toList.takeWhile (· == ' ')).length
        ((first.take (3 + sp)).toString, (afterBox.drop sp).toString)
      else ("", first)
    let checked : Option Bool := if task.isEmpty then none else some (!task.startsWith "[ ]")
    let rest := (lines.extract (j + 1) e).map fun l =>
      if isBlank l then (l, "") else if leadingSpaces l ≥ width then ((l.take width).toString, (l.drop width).toString)
      else ("", l)
    let (bs, dl) := parseDoc refs (#[firstText] ++ rest.map (·.2)) false
    -- Blocks in an item with a blank line between them make the list loose. A default layout's
    -- separators are blank lines.
    let between := match dl with
      | .node ts _ => ts.extract 2 ts.size
      | _ => Array.replicate (bs.size - 1) "\n\n"
    for t in between do
      if t != "\n" then tight := false
    let contDefaults := rest.map fun (_, l) => if isBlank l then "" else spaces width
    itemLayouts := itemLayouts.push
      (Layout.mk (#[marker, task] ++ rest.map (·.1)) (#[itemMarker (ordered0.map (·.1)) items.size, taskBox checked] ++ contDefaults) #[dl])
    items := items.push ⟨checked, bs⟩
    last := e
    -- The next item, after any blank lines.
    let mut n := e
    while n < lines.size && isBlank lines[n]! do n := n + 1
    let continues := match lines[n]?.bind listMarker with
      | some (_, o, c, _) => c == ch && o.isSome == ordered0.isSome
      | none => false
    if continues then
      let gap := "\n" ++ String.join ((lines.extract e n).toList.map (· ++ "\n"))
      if n > e then tight := false
      seps := seps.push gap
      j := n
    else break
  -- Separators between items come after the items' own layouts.
  let sep := if tight then "\n" else "\n\n"
  let between := seps.extract 0 (items.size - 1)
  let layout := Layout.mk (Array.replicate items.size "" ++ #[""] ++ between)
    (Array.replicate items.size "" ++ #[""] ++ Array.replicate between.size sep) itemLayouts
  -- Tokens at index `items.size + i` hold the separator before item `i`.
  let layout := match layout with
    | .node ts cs => Layout.node (ts.extract 0 items.size ++ #[""] ++ between) cs
    | l => l
  return checked refs lines i last ⟨.list (ordered0.map (·.1)) tight items, layout, i, last⟩

/-- Keep a parsed block only if it prints back as exactly the lines it came from. -/
partial def checked (refs : Refs) (lines : Array String) (lo hi : Nat) (p : Parsed) : Parsed :=
  let source := String.intercalate "\n" (lines.extract lo hi).toList
  if printBlock refs p.block p.layout == some source then p else ⟨.raw source, .dflt, lo, hi⟩

/-- Parse lines into blocks, with the text before, between and after them as the layout's tokens. -/
partial def parseDoc (refs : Refs) (lines : Array String) (final : Bool) : Array Block × Layout := Id.run do
  let mut parsed : Array Parsed := #[]
  let mut i := 0
  while i < lines.size do
    if isBlank lines[i]! then i := i + 1
    -- At the top, definitions are skipped like blank lines, and kept in the layout, where they can start
    -- the document or follow a blank line or another definition, but not continue a paragraph.
    else if final && (refDef lines[i]!).isSome && (i == 0 || isBlank lines[i - 1]! || (refDef lines[i - 1]!).isSome) then
      i := i + 1
    else
      let p := parseBlockAt refs lines i
      parsed := parsed.push p
      i := max p.hi (i + 1)
  if parsed.isEmpty then
    return (#[], Layout.mk #[String.intercalate "\n" lines.toList, ""] #["", ""] #[])
  let lo := parsed[0]!.lo
  let before := String.join ((lines.extract 0 lo).toList.map (· ++ "\n"))
  let hi := parsed[parsed.size - 1]!.hi
  let after := if hi ≥ lines.size then "" else "\n" ++ String.intercalate "\n" (lines.extract hi lines.size).toList
  let seps := (List.range (parsed.size - 1)).toArray.map fun k =>
    "\n" ++ String.join ((lines.extract parsed[k]!.hi parsed[k + 1]!.lo).toList.map (· ++ "\n"))
  let tokens := #[before, after] ++ seps
  let defaults := #["", if final then "\n" else ""] ++ seps.map fun _ => "\n\n"
  return (parsed.map (·.block), Layout.mk tokens defaults (parsed.map (·.layout)))
end

/-! ### The format -/

/-- A Markdown file as one raw block. Stated directly, so that `unraw (raw s) = some s` holds by `rfl`. -/
def rawValue (s : String) : PuddingDB.Value :=
  .seq #[.ctor "Pudding.Block.raw" #[("source", .str s)]]

def unrawValue : PuddingDB.Value → Option String
  | .seq #[.ctor "Pudding.Block.raw" #[("source", .str s)]] => some s
  | _ => none

/-- The definitions a document's layout keeps, between and around its blocks. -/
def layoutRefs (l : Layout) : Refs :=
  match l with
  | .node ts _ => refsIn ("\n".intercalate ts.toList)
  | _ => #[]

/-- Parse a document. Which lines are definitions does not depend on them, so a first pass finds them and
a second reads the links that use them. -/
def parse (s : String) : Array Block × Layout :=
  let lines := (s.splitOn "\n").toArray
  let refs := layoutRefs (parseDoc #[] lines true).2
  parseDoc refs lines true

def print (bs : Array Block) (l : Layout) : Option String := printDoc (layoutRefs l) bs l "\n\n" true

/-- Markdown files. Both format laws hold, whatever the parser above does. -/
def format : PuddingDB.Format PuddingDB.Value (Option Layout) :=
  PuddingDB.Format.checked
    (fun s => let (bs, l) := parse s; (PuddingDB.encode bs, l))
    (fun v l => match (PuddingDB.decode v : Except String (Array Block)) with
      | .ok bs => print bs l
      | .error _ => none)
    (fun _ => .dflt) rawValue unrawValue (fun _ => rfl)

end Pudding.MarkdownFormat
