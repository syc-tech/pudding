import MD4Lean
import PuddingCore.Content

namespace Pudding.Markdown

private def hexValue (s : String) : Nat :=
  s.foldl (init := 0) fun n c => n * 16 +
    (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)

/-- Decode one entity token. MD4C's HTML renderer supplies the named entity table. -/
private def decodeEntity (s : String) : String :=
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

private partial def readInline : MD4Lean.Text → Except String Inline
  | .normal s | .html s => return .text s
  | .nullchar => return .text "�"
  | .entity s => return .text (decodeEntity s)
  | .br _ => return .hardBreak
  | .softbr _ => return .softBreak
  | .code xs => return .code (String.join xs.toList)
  | .em xs => do return .emphasis (← xs.mapM readInline)
  | .strong xs => do return .strong (← xs.mapM readInline)
  | .del xs => do return .strike (← xs.mapM readInline)
  | .a url title _ xs => do return .link (attrText url) (attrText title) (← xs.mapM readInline)
  | .img url title xs => do return .image (attrText url) (attrText title) (← xs.mapM readInline)
  | _ => throw "unsupported inline Markdown extension"

private partial def readBlock : MD4Lean.Block → Except String Block
  | .p xs => do return .paragraph (← xs.mapM readInline)
  | .header level xs => do return .heading level (← xs.mapM readInline)
  | .hr => return .rule
  | .code info _ _ xs => return .code (attrText info) (String.join xs.toList)
  | .blockquote xs => do return .quote (← xs.mapM readBlock)
  | .ul tight _ xs => do return .list none tight (← xs.mapM item)
  | .ol tight start _ xs => do return .list (some start) tight (← xs.mapM item)
  | .table head rows => do
    return .table (← head.mapM (·.mapM readInline)) (← rows.mapM (·.mapM (·.mapM readInline)))
  | .html _ => throw "raw HTML blocks are disabled"
where
  item (v : MD4Lean.Li MD4Lean.Block) : Except String (Item Block) := do
    let checked := if v.isTask then some (v.taskChar != some ' ') else none
    return ⟨checked, ← v.contents.mapM readBlock⟩

def importPage (path source : String) (fallbackTitle : String) : Except String Page := do
  let some doc := MD4Lean.parse source (MD4Lean.MD_DIALECT_GITHUB ||| MD4Lean.MD_FLAG_NOHTML)
    | throw s!"cannot parse {path}"
  let blocks ← doc.blocks.mapM readBlock
  let title := blocks.findSome? fun
    | .heading 1 xs => some (String.join (xs.toList.map Inline.plain))
    | _ => none
  let route := (System.FilePath.mk path).withExtension "html"
  let page : Page := ⟨route.toString, title.getD fallbackTitle, blocks⟩
  discard page.checkedPath
  return page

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

private def escapeMd := escapeChars "\\`*_{}[]()#+-.!|><~&="

private partial def writeInline : Inline → String
  | .text s => escapeMd s
  | .entity s => s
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
where
  blocks (xs : Array Block) := String.intercalate "\n\n" (xs.toList.map writeBlock)

/-- Serialize the stored content, independently of its source file or template. -/
def exportPage (page : Page) : String :=
  String.intercalate "\n\n" (page.blocks.toList.map writeBlock) ++ "\n"

end Pudding.Markdown
