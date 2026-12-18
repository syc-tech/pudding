import PuddingCore.MarkdownFormat

/-! A source tree, not a browser DOM. Preserve spelling in the layout, without
inserting implied elements or executing script. A malformed document that
cannot be represented losslessly stays a single raw value. -/
namespace Pudding.HtmlFormat
open PuddingDB
open MarkdownFormat (Layout slice)

structure Attribute where
  name : String
  value : Option String
  deriving Inhabited, BEq, Encode, Decode

inductive Node where
  | element (name : String) (attributes : Array Attribute) (children : Array Node)
  | text (value : String)
  | comment (value : String)
  | doctype (value : String)
  deriving Inhabited, BEq, Encode, Decode

structure Document where
  children : Array Node
  deriving Inhabited, BEq, Encode, Decode

private def voidTag (name : String) : Bool :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta",
   "param", "source", "track", "wbr"].contains name

private def rawText (name : String) : Bool :=
  ["script", "style", "iframe", "xmp", "noembed", "noframes"].contains name

private def scan (s : Array Char) (start : Nat) (accept : Char → Bool) : Nat := Id.run do
  let mut i := start
  while i < s.size && accept s[i]! do i := i + 1
  return i

private def spaces (s : Array Char) (i : Nat) := scan s i Char.isWhitespace

private def entities (s : String) : String :=
  if s.contains '&' then MarkdownFormat.unescape (s.replace "\\" "\\\\") else s

private def spelling (s : String) : Layout :=
  if s.contains '&' || s.contains '<' || s.contains '"' || s.contains '\'' then .node #[s] #[]
  else .dflt

private def readAttribute (s : Array Char) (i k : Nat) : Option (Attribute × Layout × Nat) := do
  let j := scan s k fun c => !c.isWhitespace && !"=/>".contains c
  guard (j > k)
  let name := slice s k j
  let eq := spaces s j
  let before := slice s i k
  if s[eq]? != some '=' then return (⟨name, none⟩, .node #[before] #[], j)
  let a := spaces s (eq + 1)
  let c ← s[a]?
  let quoted := c == '"' || c == '\''
  let start := if quoted then a+1 else a
  let stop := scan s start fun x => if quoted then x != c else !x.isWhitespace && x != '>'
  guard (stop < s.size)
  let next := if quoted then stop+1 else stop
  let v := slice s start stop
  return (⟨name, some (entities v)⟩,
    .node #[before, slice s j a, slice s a start] #[spelling v], next)

private structure Children where
  nodes : Array Node := #[]
  layouts : Array Layout := #[]
  closeTag : String := ""
  next : Nat := 0
  deriving Inhabited

private def Children.add (cs : Children) (n : Node) (l := Layout.dflt) : Children :=
  { cs with nodes := cs.nodes.push n, layouts := cs.layouts.push l }

private def nameEnd (s : Array Char) (i : Nat) : Nat :=
  scan s i fun c => !c.isWhitespace && !"/>".contains c

private def tagStart (s : Array Char) (i : Nat) (parent : String) : Bool := Id.run do
  if s[i]? != some '<' then return false
  let some c := s[i+1]? | return false
  if rawText parent || parent == "title" || parent == "textarea" then
    return c == '/' && (slice s (i+2) (nameEnd s (i+2))).toLower == parent
  return c.isAlpha || c == '!' || c == '/'

private partial def readNodes (s : Array Char) (start : Nat) (parent : String)
    (depth : Nat) : Option Children := do
  guard (depth < 256)
  let mut result : Children := {}
  let mut i := start
  while i < s.size do
    if !tagStart s i parent then
      let beginText := i
      i := i+1
      while i < s.size && !tagStart s i parent do i := i+1
      let t := slice s beginText i
      result := if rawText parent then result.add (.text t)
        else result.add (.text (entities t)) (spelling t)
    else if s[i+1]? == some '/' then
      let j := nameEnd s (i+2)
      let k := spaces s j
      guard (!parent.isEmpty && s[k]? == some '>')
      if (slice s (i+2) j).toLower != parent then
        return { result with next := i } -- omitted end tag
      return { result with next := k+1, closeTag := slice s i (k+1) }
    else if slice s i (i+4) == "<!--" then
      let mut j := i+4
      while j < s.size && !(s[j]! == '-' && slice s j (j+3) == "-->") do j := j+1
      guard (j < s.size)
      result := result.add (.comment (slice s (i+4) j))
      i := j+3
    else if s[i+1]? == some '!' then
      guard ((slice s i (i+9)).toLower == "<!doctype")
      let j := scan s (i+9) (· != '>')
      guard (j < s.size)
      result := result.add (.doctype (slice s (i+9) j)) (.node #[slice s i (i+9)] #[])
      i := j+1
    else
      let j := nameEnd s (i+1)
      let original := slice s (i+1) j
      let name := original.toLower
      if parent == name && ["li", "p", "tr", "td", "th", "option"].contains name then
        return { result with next := i }
      i := j
      let mut attrs := #[]
      let mut layouts := #[]
      let mut suffix := ""
      repeat
        let k := spaces s i
        let c ← s[k]?
        if c == '>' || (c == '/' && s[k+1]? == some '>') then
          let stop := if c == '/' then k+2 else k+1
          suffix := slice s i stop
          i := stop
          break
        let (a, l, next) ← readAttribute s i k
        attrs := attrs.push a
        layouts := layouts.push l
        i := next
      let children ← if voidTag name || suffix.endsWith "/>" then pure ({ next := i } : Children)
        else readNodes s i name (depth+1)
      result := result.add (.element name attrs children.nodes)
        (.node #[original, suffix, children.closeTag] #[.node #[] layouts, .node #[] children.layouts])
      i := children.next
  return { result with next := i }

private def escape (s : String) (layout : Layout) (quote := "") : String := Id.run do
  let old := layout.tok 0 ""
  if !old.isEmpty && entities old == s then return old
  let text := (s.replace "&" "&amp;").replace "<" "&lt;"
  if quote == "\"" then return text.replace "\"" "&quot;"
  if quote == "'" then return text.replace "'" "&#39;"
  return text

private def printAttr (a : Attribute) (l : Layout) : String := Id.run do
  let key := l.tok 0 " " ++ a.name
  let some v := a.value | return key
  let q := l.tok 2 "\""
  let q := if q.isEmpty && (v.isEmpty || v.toList.any (fun c => c.isWhitespace || "'\"=>".contains c))
    then "\"" else q
  return key ++ l.tok 1 "=" ++ q ++ escape v (l.child 0) q ++ q

private partial def printNodes (nodes : Array Node) (l : Layout) (raw := false) : String := Id.run do
  let mut out := ""
  for n in nodes, i in [:nodes.size] do
    let layout := l.child i
    match n with
    | .comment v => out := out ++ "<!--" ++ v ++ "-->"
    | .doctype v => out := out ++ layout.tok 0 "<!DOCTYPE" ++ v ++ ">"
    | .text v => out := out ++ if raw then v else escape v layout
    | .element name attrs children =>
      let same := (layout.tok 0 "").toLower == name
      let tag := if same then layout.tok 0 name else name
      let suffix := if same then layout.tok 1 ">" else ">"
      let close := if same then layout.tok 2 "" else if voidTag name then "" else "</" ++ name ++ ">"
      out := out ++ "<" ++ tag
      for a in attrs, k in [:attrs.size] do
        out := out ++ printAttr a ((layout.child 0).child k)
      out := out ++ suffix ++ printNodes children (layout.child 1) (rawText name) ++ close
  return out

private def parse (s : String) : Value × Layout :=
  match readNodes s.toList.toArray 0 "" 0 with
  | some cs => (encode (Document.mk cs.nodes), .node #[] cs.layouts)
  | none => (.str "", .dflt)

private def print (v : Value) (l : Layout) : Option String := do
  let doc ← (decode v : Except String Document).toOption
  return printNodes doc.children l

def format : PuddingDB.Format Value (Option Layout) :=
  PuddingDB.Format.checked parse print (fun _ => .dflt)
    (fun s => .ctor "Html.raw" #[("source", .str s)])
    (fun | .ctor "Html.raw" #[("source", .str s)] => some s | _ => none) (fun _ => rfl)

end Pudding.HtmlFormat
