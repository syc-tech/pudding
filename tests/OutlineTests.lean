import PuddingCore
open Pudding Pudding.Outline
open Pudding.Text (Edit)

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def parse (s : String) : IO (Array Block) := IO.ofExcept (Markdown.parseRow s)

private def row (parent : String) (rank : List Nat) (name : Option String) (source : String) : IO Row := do
  return ⟨parent, rank, name, ← parse source⟩

private def outline (rows : List (String × Row)) : Rows := ⟨Std.TreeMap.ofList rows⟩

private def parsing : IO Unit := do
  check ((← parse "Area $\\pi r^2$ of [[shape]].") == #[.paragraph #[.text "Area ", .math false "" "\\pi r^2",
    .text " of ", .hole "shape", .text "."]]) "math and holes in text"
  check ((← parse "[[proof]]") == #[.hole "proof"]) "a hole on its own line"
  check ((← parse "$$e^{i\\pi} = -1$$") == #[.paragraph #[.math true "" "e^{i\\pi} = -1"]]) "display math"
  let escaped ← parse "\\[\\[shape]] and \\$5"
  check (escaped == #[.paragraph #[.text "[[shape]] and $5"]]) s!"escapes: {Lean.toJson escaped}"
  check ((← parse "```penrose variation=Kite\nSet A\n```") == #[.diagram "" "" "Set A\n" "Kite"]) "diagram"
  check ((← parse "```latex-macros\n\\newcommand{\\R}{\\mathbb R}\n```") ==
    #[.define (.macros "\\newcommand{\\R}{\\mathbb R}\n")]) "macros"
  check ((← parse "```penrose-style\ncanvas {}\n```") == #[.define (.style "canvas {}\n")]) "style"
  check ((Markdown.parseRow "[[two words]]").toOption.isNone) "names cannot have spaces"
  check ((Markdown.parseRow "[[shape|label]]").toOption.isNone) "holes have no label"
  -- Pages do not use the outline extensions.
  let page ← IO.ofExcept (Markdown.importPage "a.md" "Costs $5 and $6. ```penrose\n```" "A")
  check (page.blocks.all fun | .paragraph xs => xs.all (fun | .math .. => false | _ => true) | _ => true)
    "pages keep dollar signs as text"

/-- Writing a row's blocks as Markdown and reading them back gives the same blocks. -/
private def roundTrip : IO Unit := do
  for source in ["Area $\\pi r^2$ of [[shape]].", "[[proof]]", "$$x$$", "```penrose variation=Kite\nSet A\n```",
      "```latex-macros\n\\def\\R{\\mathbb R}\n```", "- [[a]]\n- *b* $c$", "Price: \\$5, \\[\\[not a hole]]"] do
    let blocks ← parse source
    let page : Page := ⟨"x.html", "x", blocks⟩
    check ((← parse (Markdown.exportPage page)) == blocks) s!"round trip of {source}"

private def composing : IO Unit := do
  let rows := outline [
    ("root", ← row "" [1] none "```latex-macros\n\\def\\R{\\mathbb R}\n```\n\n```penrose-domain\ntype Set\n```\n\nClaim: [[stmt]]\n\n[[proof]]\n\n[[gone]]"),
    ("s", ← row "root" [1] (some "stmt") "every $x \\in \\R$ is fine"),
    ("p", ← row "root" [2] (some "proof") "# Proof\n\nBy [[step]]."),
    ("q", ← row "p" [1] (some "step") "- not a paragraph"),
    ("n2", ← row "root" [4] none "second note"),
    ("n1", ← row "root" [3] none "```penrose\nSet A\n```"),
    ("loop", ← row "loop" [1] (some "self") "[[self]]")]
  let macros := "\\def\\R{\\mathbb R}\n"
  let expected : Array Block := #[
    .paragraph #[.text "Claim: ", .text "every ", .math false macros "x \\in \\R", .text " is fine"],
    .heading 1 #[.text "Proof"],
    .paragraph #[.text "By ", .hole "step", .text "."],
    .list none true #[⟨none, #[.list none true #[⟨none, #[.paragraph #[.text "not a paragraph"]]⟩]]⟩],
    .hole "gone",
    .list none true #[⟨none, #[.diagram "type Set\n" "" "Set A\n" ""]⟩, ⟨none, #[.paragraph #[.text "second note"]]⟩]]
  check (rows.compose "root" == expected) s!"composition: {Lean.toJson (rows.compose "root")}"
  check (rows.compose "loop" == #[.hole "self"]) "a row cannot contain itself"
  check (rows.compose "missing" == #[]) "a missing row is empty"
  let html := String.join ((rows.compose "root").toList.map toHtml)
  check ((html.splitOn "class=\"math\" data-macros=").length == 2) "math keeps its macros in HTML"
  check ((html.splitOn "<figure class=\"penrose\" data-domain=\"type Set\n\"").length == 2) "diagram"

/-- Ranks made by inserting anywhere stay in order. -/
private def ranks : IO Unit := do
  let mut order : Array (List Nat) := #[]
  let mut seed := 7
  for _ in [0:2000] do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let i := seed % (order.size + 1)
    let lo := if i == 0 then [] else order[i - 1]!
    let hi := order[i]?
    order := order.insertIdx! i (Rank.between lo hi)
  for i in [1:order.size] do
    check (order[i - 1]! < order[i]!) "ranks stay in order"
  check (order.all fun r => r.getLast? != some 0 && !r.isEmpty) "ranks leave room before them"

private def storing : IO Unit := do
  let r ← row "root" [3, 1] (some "x") "Hi $y$ and [[z]]\n\n```penrose\nSet A\n```"
  let db ← IO.ofExcept (PuddingDB.Store.empty.insert r)
  check ((← IO.ofExcept (db.query Row)) == #[r]) "rows are stored and read back"
  let blocks ← IO.ofExcept (db.query Block)
  check (blocks.contains (.diagram "" "" "Set A\n" "")) "queries find blocks nested in rows"

/-- Several people type and delete at once, and see each other's edits late and out of order. Each edit
does what its author saw, and everyone ends with the same text. -/
private def typing : IO Unit := do
  let sites := 4
  let start := Text.ofString "Shared row"
  let mut seen : Array (List Edit) := Array.replicate sites start
  let mut pending : Array (Array Text.Edit) := Array.replicate sites #[]
  let mut seed := 11
  let next := fun (seed : Nat) => (seed * 1103515245 + 12345) % 2147483648
  for step in [0:3000] do
    seed := next seed
    let site := seed % sites
    seed := next seed
    if seed % 3 == 0 && !pending[site]!.isEmpty then
      -- A late edit arrives, not necessarily the oldest one.
      seed := next seed
      let i := seed % pending[site]!.size
      seen := seen.modify site (· ++ [pending[site]![i]!])
      pending := pending.modify site (·.eraseIdx! i)
      continue
    let before := Text.text seen[site]!
    let size := before.length
    seed := next seed
    let index := seed % (size + 1)
    let edits := if seed % 4 == 0 && size > 0 then Text.deleteAt seen[site]! index (1 + seed % 3)
      else Text.typeAt seen[site]! (site + 1) index (toString (step % 10))
    let after := Text.text (seen[site]! ++ edits)
    let expected := if seed % 4 == 0 && size > 0 then
        String.ofList (before.toList.take index ++ before.toList.drop (index + 1 + seed % 3))
      else String.ofList (before.toList.take index ++ (toString (step % 10)).toList ++ before.toList.drop index)
    check (after == expected) s!"an edit does what its author saw: {before} -> {after}, not {expected}"
    seen := seen.modify site (· ++ edits)
    for other in [0:sites] do
      if other != site then pending := pending.modify other (· ++ edits.toArray)
  for site in [0:sites] do
    seen := seen.modify site (· ++ pending[site]!.toList)
  let final := Text.text seen[0]!
  check (seen.all (Text.text · == final)) "everyone ends with the same text"
  check (final.length > 100) s!"the text grew: {final}"

/-- A todo's title is rich text, so formatting in the Markdown item is kept. -/
structure Todo where
  done : Bool
  title : Array Inline
  deriving PuddingDB.Encode, PuddingDB.Decode, BEq

open PuddingDB in
/-- Markdown task items read and written as `Todo`s, through a rule the server holds. -/
private def todos : IO Unit := do
  let rule : Rule := {
    source := .ctor "Pudding.Item.mk" [
      ("blocks", .seq [.ctor "Pudding.Block.paragraph" [("body", .var 1)]]),
      ("checked", .ctor "Option.some" [("val", .var 0)])]
    view := .ctor "Todo.mk" [("done", .var 0), ("title", .var 1)] }
  let doc := encode (← parse "- [ ] buy milk\n- [x] write *proof*\n- plain\n- [x] call Ada")
  let found := rule.occurrences doc
  let read ← found.mapM fun (_, v) => IO.ofExcept (decode v : Except String Todo)
  check (read == #[⟨false, #[.text "buy milk"]⟩, ⟨true, #[.text "write ", .emphasis #[.text "proof"]]⟩,
    ⟨true, #[.text "call Ada"]⟩]) "formatted todos are read too"
  -- Write one Todo back: only that item changes.
  let (path, _) := found[0]!
  let lens := (focus path).comp rule.lens
  let some written := lens.put (encode (Todo.mk true #[.text "buy ", .strong #[.text "oat"], .text " milk"])) doc | throw (IO.userError "write refused")
  let blocks ← IO.ofExcept (decode written : Except String (Array Block))
  check (Markdown.exportPage ⟨"x.html", "x", blocks⟩ == "- [x] buy **oat** milk\n- [x] write *proof*\n- plain\n- [x] call Ada\n")
    s!"written: {Markdown.exportPage ⟨"x.html", "x", blocks⟩}"
  check (lens.put (encode (Todo.mk false #[.text "buy milk"])) doc == some doc) "an unchanged todo changes nothing"
  -- A view the rule cannot write is refused, not stored.
  check (lens.put (encode "not a todo") doc).isNone "a value of another shape is refused"

def main : IO Unit := do
  parsing
  roundTrip
  composing
  ranks
  storing
  typing
  todos
  IO.println "outline tests passed"
