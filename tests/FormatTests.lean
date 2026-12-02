import PuddingCore.MarkdownFormat
import PuddingCore.Markdown
open Pudding Pudding.MarkdownFormat

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

partial def layoutChars : Layout → Nat
  | .dflt => 0
  | .node ts cs => ts.foldl (· + ·.length) 0 + cs.foldl (· + layoutChars ·) 0
  | .spell sps => sps.foldl (· + ·.source.length) 0

partial def rawCount : Block → Nat
  | .raw _ => 1
  | .quote xs => xs.foldl (· + rawCount ·) 0
  | .list _ _ items => items.foldl (fun n i => n + i.blocks.foldl (· + rawCount ·) 0) 0
  | _ => 0

/-- Report how a file parses: exact round trip, raw blocks, and agreement with md4c. -/
def report (name source : String) (verbose : Bool := false) : IO (Nat × Nat × Bool) := do
  let (blocks, layout) := parse source
  let printed := print blocks layout
  check (printed == some source) s!"{name}: printing the parsed file does not give it back"
  let raws := blocks.foldl (· + rawCount ·) 0
  let viaFormat := (format.parse source).2.isSome
  if verbose then
    for b in blocks do
      if rawCount b > 0 then IO.println s!"  raw: {(Lean.toJson b).compress.take 160}"
  -- Compare with md4c where nothing fell back to raw.
  let same := match Markdown.parseRow source with
    | .ok theirs => (Lean.toJson theirs).compress == (Lean.toJson blocks).compress
    | .error _ => false
  if verbose && !same then
    if let .ok theirs := Markdown.parseRow source then
      let mut shown := 0
      for k in [0:max theirs.size blocks.size] do
        let a := (theirs[k]?.map fun b => (Lean.toJson b).compress).getD "-"
        let b := (blocks[k]?.map fun b => (Lean.toJson b).compress).getD "-"
        if a != b && shown < 6 then
          shown := shown + 1
          IO.println s!"  md4c:  {a.take 300}\n  ours:  {b.take 300}"
  IO.println s!"{name}: {source.length} chars, layout {layoutChars layout} chars, {blocks.size} blocks, {raws} raw, checked format {if viaFormat then "parsed" else "kept whole"}, md4c {if same then "agrees" else "differs"}"
  return (blocks.size, raws, same)

def samples : List (String × String) := [
  ("emphasis", "*a* _b_ **c** __d__ ***e*** a_b_c a*b*c *a **b** c* ~~s~~\n"),
  ("escapes", "1\\. not a list \\*x\\* \\[y] a \\_ b &amp; &copy; &#35; AT&T 5 < 6 x<y\n"),
  ("code", "`a` ``b ` c`` ` d ` `` ` ``\n"),
  ("links", "[a](http://x.org) [b](<u v> \"t\") ![i](p.png 'q') [c](/a(b)c) [d *e*](f)\n"),
  ("breaks", "line one  \nline two\\\nline three\n   indented continuation\n"),
  ("lists", "- a\n- b\n  - c\n  - d\n- e\n\n1. one\n2. two\n\n3) three\n\n* loose\n\n* list\n"),
  ("tasks", "- [ ] todo\n- [x] done *well*\n- [X] also\n- plain\n"),
  ("quote", "> a\n> b\n>\n> - c\n\n> d\n"),
  ("headings", "# A\n## B ##\n###### F\n#nope\n"),
  ("fences", "```lean\n#check Nat\n```\n\n~~~\n```\n~~~\n\n```penrose variation=Kite\nSet A\n```\n"),
  ("math", "Area $\\pi r^2$ costs $5 and $6, and $$x$$ [[hole]]\n\n[[alone]]\n"),
  ("table", "| a | b |\n|:--|--:|\n| `x` | \\| |\n|y|z|\n"),
  ("rules", "---\n\n***\n\n- - -\n"),
  ("setext", "Title\n=====\n\nSub\n---\n"),
  ("indented", "    code\n    more\n\npara\n"),
  ("reference", "[a][x]\n\n[x]: http://x.org\n"),
  ("references", "[Docs]: <https://x.org/a b> \"The docs\"\n[img]: ./i.png\n\nSee [the docs][docs], [Docs][], [docs] and ![an image][IMG].\n\n> [quoted][docs]\n\n- [listed][Docs]\n\n[unknown] stays text, and [x][nope] too.\n\n[late]: /late 'Late'\n[Late] works before or after.\n"),
  ("indented list", "Some text:\n * one\n * two\n   continued\n\n * [link](x):\n\n   - nested after a blank\n"),
  ("link text", "See [www.a.org/b](https://www.a.org/b/) and [http://x.org](http://x.org).\n"),
  ("ragged table", "| a | b |\n|---|---|\n| x | y | z |\n| only |\n"),
  ("autolink", "<http://x.org> and www.example.com and https://a.b/c\n"),
  ("lazy", "> quote\nlazy line\n\n- item\nlazy item\n"),
  ("html", "<div>\nhi\n</div>\n"),
  ("no final newline", "text"),
  ("blank start", "\n\n# A\n\n\n"),
  ("empty", ""),
  ("dataset", "```dataset name=sales\nmonth,revenue,note\njan,3,\"first, small\"\nfeb,5,\"said \"\"hi\"\"\"\n```\n\n```chart\ntype: line\ndata: sales\nx: month\ny: revenue\ntitle: Revenue\n```\n"),
  ("dataset spelled", "```dataset name=s\n\"a\",b\n\"1\",2\n```\n\n```chart\ndata: s\nx: a\ny: b\n```\n")]

/-- Text with every character that means something in Markdown. -/
def awkward : Array String := #[
  "a*b_c [d] `e` $f$ #g <h> &amp; ~~y~~ http://z.org www.w.org [[x]] \\ | !",
  "# not a heading", "1. not a list", "- not an item", "> not a quote", "  leading and trailing  ",
  "under_score snake_case_name", "tab\there", "100% * 2", "a\nb", "```", "---", "+", "=", "2) x"]

/-- Put a string into the first text of every paragraph, heading and list item. -/
partial def mutate (k : Nat) : Block → Block
  | .paragraph xs => .paragraph (inl k xs)
  | .heading l xs => .heading l (inl k xs)
  | .list s t items => .list s t (items.map fun i => ⟨i.checked, i.blocks.map (mutate (k + 1))⟩)
  | .quote bs => .quote (bs.map (mutate (k + 1)))
  | b => b
where
  inl (k : Nat) (xs : Array Inline) : Array Inline :=
    match xs.findIdx? (fun | .text _ => true | _ => false) with
    | some i => xs.modify i fun | .text t => .text (t ++ awkward[k % awkward.size]!) | x => x
    | none => xs

def lines (s : String) : Array String := (s.splitOn "\n").toArray

/-- Change one block of a file, print it with the old layout, and check that only that block changed. -/
def editOne (name source : String) : IO Unit := do
  let (blocks, layout) := parse source
  let mut tried := 0
  for i in [0:blocks.size] do
    let edited := blocks.modify i (mutate i)
    if edited == blocks then continue
    tried := tried + 1
    let some text := print edited layout
      | throw (IO.userError s!"{name}: block {i} could not be printed after an edit")
    check ((parse text).1 == edited) s!"{name}: block {i} does not read back as edited:\n{text}"
    -- Every line outside the edited block is unchanged.
    let before := lines source
    let after := lines text
    let blockLines := ((printBlock (layoutRefs layout) blocks[i]! (layout.child i)).getD "").splitOn "\n" |>.length
    let common := (List.range (min before.size after.size)).takeWhile (fun k => before[k]! == after[k]!) |>.length
    let tail := (List.range (min before.size after.size)).takeWhile
      (fun k => before[before.size - 1 - k]! == after[after.size - 1 - k]!) |>.length
    check (before.size == after.size && common + tail + blockLines ≥ before.size)
      s!"{name}: editing block {i} changed lines outside it"
  IO.println s!"{name}: {tried} single-block edits printed, read back exactly and kept the other lines"

/-- Writing a `Todo` through the format and a rule changes one line of the file. -/
def todoThroughFile : IO Unit := do
  let source := "# Tasks\n\n* [ ] buy  milk\n* [x] write *proof*\n\nNotes   stay as they are.\n"
  let rule : PuddingDB.Rule := {
    source := .ctor "Pudding.Item.mk" [
      ("blocks", .seq [.ctor "Pudding.Block.paragraph" [("body", .var 1)]]),
      ("checked", .ctor "Option.some" [("val", .var 0)])]
    view := .ctor "Todo.mk" [("done", .var 0), ("title", .var 1)] }
  let file := format.lens
  let some doc := file.get source | throw (IO.userError "read")
  let some (path, _) := (rule.occurrences doc)[0]? | throw (IO.userError "no todo")
  let todo := (file.comp (PuddingDB.focus path)).comp rule.lens
  let view := PuddingDB.Value.ctor "Todo.mk" #[("done", PuddingDB.encode true),
    ("title", PuddingDB.encode #[Inline.text "buy oat milk"])]
  let some written := todo.put view source | throw (IO.userError "the write was refused")
  check (written == "# Tasks\n\n* [x] buy oat milk\n* [x] write *proof*\n\nNotes   stay as they are.\n")
    s!"todo written through the file:\n{written}"
  check (todo.get written == some view) "and reads back"

def datasets : IO Unit := do
  let (bs, _) := parse "```dataset name=sales\nmonth,revenue\njan,3\nfeb,5\n```\n\n```chart\ntype: bar\ndata: sales\nx: month\ny: revenue\n```\n"
  check (bs == #[.dataset "sales" #["month", "revenue"] #[#["jan", "3"], #["feb", "5"]], .chart "bar" "sales" "month" "revenue" ""])
    s!"datasets and charts: {(Lean.toJson bs).compress}"
  -- A ragged table is not a dataset, so it stays a code block.
  let (bs, _) := parse "```dataset name=x\na,b\n1\n```\n"
  check (match bs with | #[.code _ _] => true | _ => false) "a ragged table stays code"

/-- A reference link is a link like any other. Changing its destination writes it inline, and the
definition stays. -/
def references : IO Unit := do
  let source := "Read [the guide][g].\n\n[g]: https://x.org/guide\n"
  let (bs, l) := parse source
  check (bs == #[.paragraph #[.text "Read ", .link "https://x.org/guide" "" #[.text "the guide"], .text "."]]) s!"a reference link: {(Lean.toJson bs).compress}"
  check (print bs l == some source) "printed as written"
  let moved := #[Block.paragraph #[.text "Read ", .link "https://x.org/new" "" #[.text "the guide"], .text "."]]
  check (print moved l == some "Read [the guide](https://x.org/new).\n\n[g]: https://x.org/guide\n") s!"a moved link: {print moved l}"
  -- A definition cannot continue a paragraph, so this is text.
  let (bs, _) := parse "Text\n[g]: /x\n"
  check (match bs with | #[.paragraph _] => true | _ => false) "a definition inside a paragraph is text"

def main (args : List String) : IO Unit := do
  -- `formatTests --files A B …` reports on other files instead.
  if args.head? == some "--files" then
    let mut good := 0
    let mut all := 0
    for path in args.tail.filter (· != "-v") do
      let (_, raws, same) ← report path (← IO.FS.readFile path) (args.contains "-v")
      all := all + 1
      if raws == 0 && same then good := good + 1
    IO.println s!"{good} of {all} files parse fully and agree with md4c"
    return
  datasets
  references
  let mut differ := #[]
  for (name, source) in samples do
    let (_, raws, same) ← report name source (args.contains "-v")
    if !same || raws > 0 then differ := differ.push name
  check differ.isEmpty s!"these differ from md4c: {differ}"
  for path in ["README.md", "pudding-db/README.md", "docs/index.md.tpl"] do
    let source ← IO.FS.readFile path
    let (_, raws, same) ← report path source (args.contains "-v")
    check (raws == 0 && same) s!"{path} should parse fully and agree with md4c"
    editOne path source
  for (name, source) in samples do
    editOne name source
  todoThroughFile
  IO.println "format tests passed"
