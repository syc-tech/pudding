import PuddingCore.MarkdownFormat

/-! LaTeX as a file format. A document is a sequence of nodes, read the way TeX reads them:

* text, where a run of spaces and single line breaks means one space, and `\%`, `\$`, `\&`, `\#`, `\_`,
  `\{` and `\}` are the characters themselves;
* `Latex.par` for a blank line;
* `Latex.cmd` with a name, a star, and the `[optional]` and `{required}` arguments right after it;
* `Latex.env` for `\begin{name}…\end{name}`, with its arguments and body;
* `Latex.math` for `$…$`, `$$…$$`, `\(…\)` and `\[…\]`;
* `Latex.group` for `{…}` that is not an argument;
* `Latex.verbatim` for environments whose body TeX does not read, such as `verbatim`.

Comments, the spaces TeX skips after a command word, line wrapping and the choice of math delimiters are
layout. `Format.checked` makes the format laws hold; a document the parser does not reproduce is kept
raw. Commands do not declare how many arguments they take, so every `[…]` and `{…}` that follows a
command is read as its argument, as TeX itself would for most commands. -/

namespace Pudding.LatexFormat
open PuddingDB
open MarkdownFormat (Layout Spelling slice spaces)

def verbatimNames : List String := ["verbatim", "verbatim*", "lstlisting", "minted", "comment", "Verbatim"]
def escapable : String := "%$&#_{}"

def text (s : String) : Value := .str s
def par : Value := .ctor "Latex.par" #[]
def group (body : Array Value) : Value := .ctor "Latex.group" #[("body", .seq body)]
def opt (body : Array Value) : Value := .ctor "Latex.opt" #[("body", .seq body)]
def req (body : Array Value) : Value := .ctor "Latex.req" #[("body", .seq body)]
def cmd (name : String) (star : Bool) (args : Array Value) : Value :=
  .ctor "Latex.cmd" #[("args", .seq args), ("name", .str name), ("star", encode star)]
def env (name : String) (args body : Array Value) : Value :=
  .ctor "Latex.env" #[("args", .seq args), ("body", .seq body), ("name", .str name)]
def math (display : Bool) (body : Array Value) : Value :=
  .ctor "Latex.math" #[("body", .seq body), ("display", encode display)]
def verbatim (name text : String) : Value := .ctor "Latex.verbatim" #[("name", .str name), ("text", .str text)]

/-! ### Reading -/

structure Parsed where
  value : Value
  layout : Layout
  deriving Inhabited

/-- A run of spaces, line breaks and comments starting at `i`: where it ends, whether it has a blank
line, and whether it means a space. -/
def whitespace (cs : Array Char) (i : Nat) : Nat × Bool × Bool := Id.run do
  let mut j := i
  let mut newlines := 0
  let mut blank := false
  let space := cs[i]? == some ' ' || cs[i]? == some '\t' || cs[i]? == some '\n'
  while j < cs.size && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\n' || cs[j]! == '%') do
    if cs[j]! == '%' then
      -- A comment runs to the end of its line, and takes the line break with it.
      while j < cs.size && cs[j]! != '\n' do j := j + 1
      j := j + 1
      newlines := 0
    else
      if cs[j]! == '\n' then
        newlines := newlines + 1
        if newlines ≥ 2 then blank := true
      j := j + 1
  return (min j cs.size, blank, space)

def isLetter (c : Char) : Bool := c.isAlpha || c == '@'

/-- What stops a body: the end of the input, a closing brace or bracket, `\end{name}`, or a math
delimiter. -/
inductive Stop where
  | eof | brace | bracket | env (name : String) | math (closer : String)
  deriving BEq, Inhabited

def atWord (cs : Array Char) (i : Nat) (w : String) : Bool := slice cs i (i + w.length) == w

mutual
/-- Read nodes from `i` until `stop`. Returns the nodes, their layouts, and where reading ended (at the
stop, which the caller consumes). -/
partial def body (cs : Array Char) (i : Nat) (stop : Stop) : Option (Array Parsed × Nat) := do
  let mut out : Array Parsed := #[]
  -- Text being collected: its value and its spellings.
  let mut tv := ""
  let mut sps : Array Spelling := #[]
  let mut j := i
  let flush := fun (out : Array Parsed) (tv : String) (sps : Array Spelling) =>
    if tv.isEmpty && sps.isEmpty then out
    else out.push ⟨text tv, if sps.isEmpty then .dflt else .spell sps⟩
  repeat
    if j ≥ cs.size then
      if stop == .eof then break else none
    let c := cs[j]!
    match stop with
    | .brace => if c == '}' then break
    | .bracket => if c == ']' then break
    | .env name => if atWord cs j ("\\end{" ++ name ++ "}") then break
    | .math closer => if atWord cs j closer then break
    | .eof => pure ()
    if c == ' ' || c == '\t' || c == '\n' || c == '%' then
      let (e, blank, space) := whitespace cs j
      let src := slice cs j e
      if blank then
        out := flush out tv sps
        tv := ""; sps := #[]
        out := out.push ⟨par, if src == "\n\n" then .dflt else .node #[src] #[]⟩
      else
        let v := if space then " " else ""
        if src != v then sps := sps.push ⟨tv.length, v.length, src⟩
        tv := tv ++ v
      j := e
    else if c == '\\' && (cs[j + 1]?.map (fun ch => escapable.toList.contains ch)) == some true then
      sps := sps.push ⟨tv.length, 1, slice cs j (j + 2)⟩
      tv := tv.push cs[j + 1]!
      j := j + 2
    else if c == '\\' || c == '{' || c == '$' then
      out := flush out tv sps
      tv := ""; sps := #[]
      let (p, e) ← node cs j
      out := out.push p
      j := e
    else if c == '}' || (c == ']' && stop == .bracket) then none
    else
      -- A special character written plainly, such as `&` in a table or `_` in math.
      if escapable.toList.contains c then sps := sps.push ⟨tv.length, 1, c.toString⟩
      tv := tv.push c
      j := j + 1
  return (flush out tv sps, j)

/-- Read one node that starts with `\`, `{` or `$`. -/
partial def node (cs : Array Char) (i : Nat) : Option (Parsed × Nat) := do
  let c := cs[i]!
  if c == '{' then
    let (b, e) ← body cs (i + 1) .brace
    return (⟨group (b.map (·.value)), .node #[] (b.map (·.layout))⟩, e + 1)
  if c == '$' then
    let display := cs[i + 1]? == some '$'
    let opener := if display then "$$" else "$"
    let (b, e) ← body cs (i + opener.length) (.math opener)
    return (⟨math display (b.map (·.value)), .node #[opener, opener] (b.map (·.layout))⟩, e + opener.length)
  -- A backslash.
  match cs[i + 1]? with
  | some '(' =>
    let (b, e) ← body cs (i + 2) (.math "\\)")
    return (⟨math false (b.map (·.value)), .node #["\\(", "\\)"] (b.map (·.layout))⟩, e + 2)
  | some '[' =>
    let (b, e) ← body cs (i + 2) (.math "\\]")
    return (⟨math true (b.map (·.value)), .node #["\\[", "\\]"] (b.map (·.layout))⟩, e + 2)
  | some n =>
    let mut j := i + 1
    let name ← if isLetter n then
        while j < cs.size && isLetter cs[j]! do j := j + 1
        pure (slice cs (i + 1) j)
      else
        j := i + 2
        pure n.toString
    let star := isLetter n && cs[j]? == some '*'
    if star then j := j + 1
    if name == "begin" then return ← environment cs i j
    if name == "end" then none
    -- Spaces after a command word are not text. Arguments may follow them.
    let mut gaps : Array String := #[]
    let mut args : Array Parsed := #[]
    repeat
      let (e, blank, _) := if isLetter n then whitespace cs j else (j, false, false)
      if blank then break
      match cs[e]? with
      | some '{' =>
        let (b, k) ← body cs (e + 1) .brace
        gaps := gaps.push (slice cs j e)
        args := args.push ⟨req (b.map (·.value)), .node #[] (b.map (·.layout))⟩
        j := k + 1
      | some '[' =>
        if args.any (fun a => match a.value with | .ctor "Latex.req" _ => true | _ => false) then break
        let (b, k) ← body cs (e + 1) .bracket
        gaps := gaps.push (slice cs j e)
        args := args.push ⟨opt (b.map (·.value)), .node #[] (b.map (·.layout))⟩
        j := k + 1
      | _ => break
    -- What TeX skips after a command word with nothing after it.
    let skipped := if isLetter n && args.isEmpty then
        let (e, blank, _) := whitespace cs j
        if blank then "" else slice cs j e
      else ""
    j := j + skipped.length
    let layout := Layout.mk (#[skipped] ++ gaps) (#[if isLetter n && args.isEmpty then " " else ""] ++ gaps.map fun _ => "")
      (args.map (·.layout))
    return (⟨cmd name star (args.map (·.value)), layout⟩, j)
  | none => none

/-- `\begin{name}` at `i`, with `j` just after `\begin`. -/
partial def environment (cs : Array Char) (i j : Nat) : Option (Parsed × Nat) := do
  if cs[j]? != some '{' then none
  let mut k := j + 1
  while k < cs.size && cs[k]! != '}' do k := k + 1
  let name := slice cs (j + 1) k
  if name.isEmpty || k ≥ cs.size then none
  let closer := "\\end{" ++ name ++ "}"
  let mut p := k + 1
  if verbatimNames.contains name then
    let mut e := p
    while e < cs.size && !atWord cs e closer do e := e + 1
    if e ≥ cs.size then none
    return (⟨verbatim name (slice cs p e), .dflt⟩, e + closer.length)
  -- Arguments directly after `\begin{name}`.
  let mut args : Array Parsed := #[]
  repeat
    match cs[p]? with
    | some '{' =>
      let (b, e) ← body cs (p + 1) .brace
      args := args.push ⟨req (b.map (·.value)), .node #[] (b.map (·.layout))⟩
      p := e + 1
    | some '[' =>
      let (b, e) ← body cs (p + 1) .bracket
      args := args.push ⟨opt (b.map (·.value)), .node #[] (b.map (·.layout))⟩
      p := e + 1
    | _ => break
  let (b, e) ← body cs p (.env name)
  return (⟨env name (args.map (·.value)) (b.map (·.value)),
    .node #[] #[.node #[] (args.map (·.layout)), .node #[] (b.map (·.layout))]⟩, e + closer.length)
end

/-! ### Printing -/

def escapeText (s : String) : String :=
  String.join (s.toList.map fun c => if escapable.toList.contains c then "\\" ++ c.toString else c.toString)

/-- Text with its spellings: each spelling replaces its characters, in order. -/
def printText (s : String) (l : Layout) : String :=
  match l with
  | .spell sps => Id.run do
    let cs := s.toList.toArray
    let mut out := ""
    let mut pos := 0
    for sp in sps do
      if sp.start < pos || sp.start + sp.length > cs.size then return escapeText s
      out := out ++ escapeText (slice cs pos sp.start) ++ sp.source
      pos := sp.start + sp.length
    return out ++ escapeText (slice cs pos cs.size)
  | _ => escapeText s

def children : Layout → Array Layout
  | .node _ cs => cs
  | _ => #[]

mutual
partial def printNodes (vs : Array Value) (ls : Array Layout) : Option String := do
  let mut out := ""
  for (v, i) in vs.zipIdx do out := out ++ (← printNode v (ls.getD i .dflt))
  return out

partial def printNode (v : Value) (l : Layout) : Option String := do
  match v with
  | .str s => return printText s l
  | .ctor "Latex.par" #[] => return l.tok 0 "\n\n"
  | .ctor "Latex.group" #[("body", .seq b)] => return "{" ++ (← printNodes b (children l)) ++ "}"
  | .ctor "Latex.math" #[("body", .seq b), ("display", d)] =>
    let display := d == encode true
    let (o, c) := (l.tok 0 (if display then "\\[" else "$"), l.tok 1 (if display then "\\]" else "$"))
    let fits := if display then (o, c) == ("$$", "$$") || (o, c) == ("\\[", "\\]")
      else (o, c) == ("$", "$") || (o, c) == ("\\(", "\\)")
    let (o, c) := if fits then (o, c) else if display then ("\\[", "\\]") else ("$", "$")
    return o ++ (← printNodes b (children l)) ++ c
  | .ctor "Latex.cmd" #[("args", .seq args), ("name", .str name), ("star", st)] =>
    let word := !name.isEmpty && name.all isLetter
    let mut out := "\\" ++ name ++ (if st == encode true then "*" else "")
    for (a, i) in args.zipIdx do
      let gap := l.tok (i + 1) ""
      let gap := if gap.all (fun c => c == ' ' || c == '\t' || c == '\n') && !gap.contains '\n' then gap else ""
      out := out ++ (if word then gap else "") ++ (← printArg a (l.child i))
    if word && args.isEmpty then
      let skipped := l.tok 0 " "
      let ok := skipped.isEmpty || (whitespace skipped.toList.toArray 0).1 == skipped.length &&
        !(whitespace skipped.toList.toArray 0).2.1
      out := out ++ (if ok then skipped else " ")
    return out
  | .ctor "Latex.env" #[("args", .seq args), ("body", .seq b), ("name", .str name)] =>
    let argLayouts := children (l.child 0)
    let mut out := "\\begin{" ++ name ++ "}"
    for (a, i) in args.zipIdx do out := out ++ (← printArg a (argLayouts.getD i .dflt))
    return out ++ (← printNodes b (children (l.child 1))) ++ "\\end{" ++ name ++ "}"
  | .ctor "Latex.verbatim" #[("name", .str name), ("text", .str t)] =>
    return "\\begin{" ++ name ++ "}" ++ t ++ "\\end{" ++ name ++ "}"
  | _ => none

partial def printArg (a : Value) (l : Layout) : Option String := do
  match a with
  | .ctor "Latex.req" #[("body", .seq b)] => return "{" ++ (← printNodes b (children l)) ++ "}"
  | .ctor "Latex.opt" #[("body", .seq b)] => return "[" ++ (← printNodes b (children l)) ++ "]"
  | _ => none
end

/-! ### The format -/

def docName := "Latex.document"

def parse (s : String) : Value × Layout :=
  let cs := s.toList.toArray
  match body cs 0 .eof with
  | some (nodes, _) => (.ctor docName #[("body", .seq (nodes.map (·.value)))], .node #[] (nodes.map (·.layout)))
  | none => (.ctor docName #[], .node #["unparsed"] #[])

def print (v : Value) (l : Layout) : Option String :=
  match v with
  | .ctor "Latex.document" #[("body", .seq nodes)] => printNodes nodes (children l)
  | _ => none

def rawValue (s : String) : Value := .ctor "Latex.raw" #[("source", .str s)]
def unrawValue : Value → Option String
  | .ctor "Latex.raw" #[("source", .str s)] => some s
  | _ => none

/-- LaTeX files. Both format laws hold, whatever the parser does. -/
def format : PuddingDB.Format Value (Option Layout) :=
  PuddingDB.Format.checked parse print (fun _ => .dflt) rawValue unrawValue (fun _ => rfl)

end Pudding.LatexFormat
