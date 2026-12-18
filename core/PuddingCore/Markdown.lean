import MD4Lean
import PuddingCore.Content
import PuddingCore.Data

namespace Pudding.Markdown

private def hexValue (s : String) : Nat :=
  s.foldl (init := 0) fun n c => n * 16 +
    (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)

/-- Decode one entity token. MD4C's HTML renderer supplies the named entity table. -/
def decodeEntity (s : String) : String :=
  let body := ((s.drop 1).dropEnd 1).toString
  if body.startsWith "#" then
    let digits := (body.drop 1).toString
    let code := if digits.startsWith "x" || digits.startsWith "X" then hexValue (digits.drop 1).toString
      else digits.toNat?.getD 0
    let c := Char.ofNat code
    if c == '\x00' then "\uFFFD" else String.singleton c
  else match MD4Lean.renderHtml s MD4Lean.MD_FLAG_NOHTML 0 with
    | none => s
    | some html =>
      let text := ((html.dropPrefix "<p>").dropSuffix "</p>\n").toString
      (((text.replace "&lt;" "<").replace "&gt;" ">").replace "&quot;" "\"").replace "&amp;" "&"

private def attrText (xs : Array MD4Lean.AttrText) : String :=
  String.join <| xs.toList.map fun
    | .normal s => s
    | .entity s => decodeEntity s
    | .nullchar => "�"

/-- The names that `[[name]]` can refer to. -/
def validName (name : String) : Bool :=
  !name.isEmpty && name.toList.all fun c => c.isAlphanum || c == '-' || c == '_'

/-- Join neighbouring text, so equal rows always have equal values. -/
private def joinText (xs : Array Inline) : Array Inline :=
  xs.foldl (init := #[]) fun acc x => match acc.back?, x with
    | some (.text a), .text b => acc.pop.push (.text (a ++ b))
    | _, _ => acc.push x

private partial def readInline (outline : Bool) : MD4Lean.Text → Except String Inline
  | .normal s => return .text s
  | .html s => return .htmlTag s
  | .nullchar => return .text "�"
  | .entity s => return .text (decodeEntity s)
  | .br _ => return .hardBreak
  | .softbr _ => return .softBreak
  | .code xs => return .code (String.join xs.toList)
  | .em xs => do return .emphasis (← readInlines outline xs)
  | .strong xs => do return .strong (← readInlines outline xs)
  | .del xs => do return .strike (← readInlines outline xs)
  | .a url title _ xs => do return .link (attrText url) (attrText title) (← readInlines outline xs)
  | .img url title xs => do return .image (attrText url) (attrText title) (← readInlines outline xs)
  | .latexMath xs => return .math false "" (String.join xs.toList)
  | .latexMathDisplay xs => return .math true "" (String.join xs.toList)
  | .wikiLink target xs => do
    let name := attrText target
    let label := String.join ((← readInlines outline xs).toList.map Inline.plain)
    unless validName name && (label.isEmpty || label == name) do
      throw s!"write [[name]] for a nested row, where the name has only letters, digits, '-' and '_'"
    return .hole name
  | _ => throw "unsupported inline Markdown extension"
where
  readInlines (outline : Bool) (xs : Array MD4Lean.Text) : Except String (Array Inline) := do
    let ys ← xs.mapM (readInline outline)
    return if outline then joinText ys else ys

/-- The words after a fence's language, as `key=value` settings. -/
private def settings (info : String) : List (String × String) :=
  ((info.splitOn " ").drop 1).filterMap fun word =>
    match word.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none

private def fenced (info body : String) : Option Block :=
  match (info.splitOn " ").head? with
  | some "penrose" => some (.diagram "" "" body (((settings info).lookup "variation").getD ""))
  | some "latex-macros" => some (.define (.macros body))
  | some "penrose-domain" => some (.define (.domain body))
  | some "penrose-style" => some (.define (.style body))
  | some "dataset" | some "chart" | some "include" => Data.fenced info body
  | _ => none

private partial def readBlock (outline : Bool) : MD4Lean.Block → Except String Block
  | .p xs => do
    match ← readInline.readInlines outline xs with
    | #[.hole name] => return .hole name
    | inlines => return .paragraph inlines
  | .header level xs => do return .heading level (← readInline.readInlines outline xs)
  | .hr => return .rule
  | .code info _ _ xs =>
    let info := attrText info
    let body := String.join xs.toList
    return (if outline then fenced info body else none).getD (.code info body)
  | .blockquote xs => do return .quote (← xs.mapM (readBlock outline))
  | .ul tight _ xs => do return .list none tight (← xs.mapM item)
  | .ol tight start _ xs => do return .list (some start) tight (← xs.mapM item)
  | .table head rows => do
    return .table (← head.mapM (readInline.readInlines outline)) (← rows.mapM (·.mapM (readInline.readInlines outline)))
  | .html _ => throw "raw HTML blocks are disabled"
where
  item (v : MD4Lean.Li MD4Lean.Block) : Except String (Item Block) := do
    let checked := if v.isTask then some (v.taskChar != some ' ') else none
    return ⟨checked, ← v.contents.mapM (readBlock outline)⟩

def importPage (path source : String) (fallbackTitle : String) : Except String Page := do
  let some doc := MD4Lean.parse source (MD4Lean.MD_DIALECT_GITHUB ||| MD4Lean.MD_FLAG_NOHTML)
    | throw s!"cannot parse {path}"
  let blocks ← doc.blocks.mapM (readBlock false)
  let title := blocks.findSome? fun
    | .heading 1 xs => some (String.join (xs.toList.map Inline.plain))
    | _ => none
  let route := (System.FilePath.mk path).withExtension "html"
  let page : Page := ⟨route.toString, title.getD fallbackTitle, blocks⟩
  discard page.checkedPath
  return page

/-- Parse a post from another site: GitHub Markdown with `$math$`, but no `[[name]]`, since a post is not
part of an outline. -/
def parsePost (source : String) (html := false) : Except String (Array Block) := do
  -- Tokenize tags individually so Markdown inside a container is still parsed.
  let mode := if html then MD4Lean.MD_FLAG_NOHTMLBLOCKS else MD4Lean.MD_FLAG_NOHTML
  let flags := MD4Lean.MD_DIALECT_GITHUB ||| mode ||| MD4Lean.MD_FLAG_LATEXMATHSPANS
  let some doc := MD4Lean.parse source flags | throw "cannot parse this Markdown"
  doc.blocks.mapM (readBlock true)

/-- Parse one outline row. Rows also allow `$math$`, `[[name]]` for a nested row, and fenced
`penrose`, `latex-macros`, `penrose-domain` and `penrose-style` blocks. -/
def parseRow (source : String) : Except String (Array Block) := do
  let flags := MD4Lean.MD_DIALECT_GITHUB ||| MD4Lean.MD_FLAG_NOHTML ||| MD4Lean.MD_FLAG_LATEXMATHSPANS |||
    MD4Lean.MD_FLAG_WIKILINKS
  let some doc := MD4Lean.parse source flags | throw "cannot parse this row"
  doc.blocks.mapM (readBlock true)

private def repeatChar (c : Char) (n : Nat) := String.ofList (List.replicate n c)

private def delimiter (s : String) (c : Char) (minimum : Nat) : String :=
  let (longest, _) := s.foldl (init := (0, 0)) fun (longest, run) ch =>
    if ch == c then (max longest (run+1), run+1) else (longest, 0)
  repeatChar c (max minimum (longest+1))

/-- Escape the given punctuation. Encode line breaks and tabs as entities so they stay literal. -/
private def escapeChars (special s : String) : String :=
  String.join <| s.toList.map fun c =>
    if special.contains c then "\\" ++ String.singleton c
    else if c == '\n' || c == '\r' || c == '\t' then s!"&#{c.toNat};"
    else String.singleton c

private def escapeMd := escapeChars "\\`*_{}[]()#+-.!|><~&=$"

private partial def writeInline : Inline → String
  | .text s => escapeMd s
  | .entity s | .htmlTag s => s
  | .hardBreak => "  \n"
  | .softBreak => "\n"
  | .code s =>
    let fence := delimiter s '`' 1
    let pad := s.startsWith "`" || s.endsWith "`" ||
      (s.startsWith " " && s.endsWith " " && !s.trimAscii.isEmpty)
    fence ++ (if pad then " " ++ s ++ " " else s) ++ fence
  | .emphasis xs => "*" ++ body xs ++ "*"
  | .strong xs => "**" ++ body xs ++ "**"
  | .strike xs => "~~" ++ body xs ++ "~~"
  | .link url title xs => link "" url title xs
  | .image url title xs => link "!" url title xs
  | .math display _ tex => if display then "$$" ++ tex ++ "$$" else "$" ++ tex ++ "$"
  | .hole name => "[[" ++ name ++ "]]"
where
  body (xs : Array Inline) := String.join (xs.toList.map writeInline)
  link mark (url title : String) xs :=
    let dest := escapeChars "\\<>&" url
    let label := if title.isEmpty then "" else " \"" ++ escapeChars "\\\"&" title ++ "\""
    mark ++ "[" ++ body xs ++ "](<" ++ dest ++ ">" ++ label ++ ")"

private def inlines (xs : Array Inline) := String.join (xs.toList.map writeInline)

private partial def writeBlock : Block → String
  | .paragraph xs => inlines xs
  | .heading level xs => repeatChar '#' level ++ " " ++ inlines xs
  | .rule => "---"
  | .code info s =>
    let fence := delimiter s (if info.contains '`' then '~' else '`') 3
    fence ++ escapeChars "\\&" info ++ "\n" ++ s ++ (if s.isEmpty || s.endsWith "\n" then "" else "\n") ++ fence
  | .quote xs =>
    String.intercalate "\n" (((blocks xs).splitOn "\n").map ("> " ++ ·))
  | .list start tight items => Id.run do
    let mut lines := #[]
    for (item, i) in items.zipIdx do
      let mark := (start.map (fun n => toString (n+i) ++ ". ")).getD "- "
      let task := item.checked.elim "" (fun b => if b then "[x] " else "[ ] ")
      let separator := if tight then "\n" else "\n\n"
      let text := task ++ String.intercalate separator (item.blocks.toList.map writeBlock)
      lines := lines.push (mark ++ text.replace "\n" ("\n" ++ repeatChar ' ' mark.length))
    return String.intercalate (if tight then "\n" else "\n\n") lines.toList
  | .table head rows =>
    let row := fun (cells : Array String) => "| " ++ String.intercalate " | " cells.toList ++ " |"
    let cells := fun (xs : Array (Array Inline)) => row (xs.map inlines)
    String.intercalate "\n" ([cells head, row (head.map fun _ => "---")] ++ rows.toList.map cells)
  | .diagram domain style substance variation =>
    let defs := (if domain.isEmpty then [] else [fence "penrose-domain" domain]) ++
      (if style.isEmpty then [] else [fence "penrose-style" style])
    let info := if variation.isEmpty then "penrose" else "penrose variation=" ++ variation
    String.intercalate "\n\n" (defs ++ [fence info substance])
  | .define (.macros tex) => fence "latex-macros" tex
  | .define (.domain s) => fence "penrose-domain" s
  | .define (.style s) => fence "penrose-style" s
  | .dataset name columns rows => fence ("dataset name=" ++ name) (Data.datasetBody columns rows)
  | .chart kind dataset x y title => fence "chart" (Data.chartBody kind dataset x y title)
  | .include url => fence "include" (Data.includeBody url)
  | .hole name => "[[" ++ name ++ "]]"
  | .raw source => source
where
  fence (info s : String) :=
    let mark := delimiter s '`' 3
    mark ++ info ++ "\n" ++ s ++ (if s.isEmpty || s.endsWith "\n" then "" else "\n") ++ mark
  blocks (xs : Array Block) := String.intercalate "\n\n" (xs.toList.map writeBlock)

/-- Serialize the stored content, independently of its source file or template. -/
def exportPage (page : Page) : String :=
  String.intercalate "\n\n" (page.blocks.toList.map writeBlock) ++ "\n"

end Pudding.Markdown
