import PuddingCore.Files
open Pudding PuddingDB PuddingDB.History PuddingDB.Repo

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def todoRule : Rule := {
  source := .ctor "Pudding.Item.mk" [
    ("blocks", .seq [.ctor "Pudding.Block.paragraph" [("body", .var 1)]]),
    ("checked", .ctor "Option.some" [("val", .var 0)])]
  view := .ctor "Todo.mk" [("done", .var 0), ("title", .var 1)] }

/-- An application marks the first todo in a file done, through the database only. -/
private def markDone (root : System.FilePath) (path : String) : IO Unit := do
  let head ← Version.current root
  let some t ← head.pointer? Files.scope path | throw (IO.userError s!"{path} is not stored")
  let some (place, view) := (todoRule.occurrences t.value)[0]? | throw (IO.userError "no todo")
  let .ctor n args := view | throw (IO.userError "not a todo")
  let done := Value.ctor n (args.map fun (k, v) => if k == "done" then (k, encode true) else (k, v))
  let some value := ((focus place).comp todoRule.lens).put done t.value | throw (IO.userError "refused")
  let tx : Transaction := { base := head.id, message := "Done", changes := #[], moves := some #[(⟨Files.scope, path, some { t with value }⟩ : Move)] }
  let .ok _ ← publish root "app" tx
    | throw (IO.userError "the app's commit was refused")

/-- An application replaces a whole text file. -/
private def replaceText (root : System.FilePath) (path text : String) : IO Unit := do
  let head ← Version.current root
  let tx : Transaction := { base := head.id, message := "Edit", changes := #[], moves := some #[(⟨Files.scope, path, some (Files.text.read text)⟩ : Move)] }
  let .ok _ ← publish root "app" tx
    | throw (IO.userError "the app's commit was refused")

def main : IO Unit := IO.FS.withTempDir fun root => do
  let site := root / "site"
  IO.FS.createDirAll (site / "guides")
  let todo := "# Week\n\n* [ ] buy  milk\n* [ ] call _Ada_\n\nNotes   stay   as they are.\n"
  IO.FS.writeFile (site / "todo.md") todo
  IO.FS.writeFile (site / "guides" / "start.md") "Start *here*.\n"
  IO.FS.writeFile (site / "notes.txt") "plain\ntext\n"
  IO.FS.writeFile (site / ".hidden") "never stored"
  IO.FS.writeBinFile (site / "image.bin") (ByteArray.mk #[0xff, 0xfe, 0x00])

  -- The first sync stores every text file.
  let r ← Files.sync root site "me"
  check (r.committed.isSome && r.written.isEmpty && r.skipped == #["image.bin"]) s!"first sync: {repr r}"
  let head ← Version.current root
  let stored ← Files.pointersOf head
  check (stored.size == 3 && stored.contains "guides/start.md") "three files are stored"
  check ((stored.get? "todo.md").map (·.value) == some (Files.markdown.read todo).value)
    "a Markdown file is stored as its blocks"

  -- Nothing changed, so nothing is committed.
  let r ← Files.sync root site "me"
  check (r.committed.isNone && r.written.isEmpty) "a second sync changes nothing"

  -- An application changes a file in the database; the file on disk changes in one line.
  markDone root "todo.md"
  let r ← Files.sync root site "me"
  check (r.written == #["todo.md"]) s!"the changed file is written: {repr r}"
  check ((← IO.FS.readFile (site / "todo.md")) ==
    "# Week\n\n* [x] buy  milk\n* [ ] call _Ada_\n\nNotes   stay   as they are.\n") "the layout is kept"

  -- Edits on disk and in the database to different files merge.
  IO.FS.writeFile (site / "guides" / "start.md") "Start *here*, then go on.\n"
  replaceText root "notes.txt" "changed in the app\n"
  let r ← Files.sync root site "me"
  check (r.committed.isSome && r.written == #["notes.txt"]) s!"edits in both places merge: {repr r}"
  check ((← IO.FS.readFile (site / "notes.txt")) == "changed in the app\n") "the app's edit reaches the disk"
  check (((← Files.pointersOf (← Version.current root)).get? "guides/start.md").map (·.value) ==
    some (Files.markdown.read "Start *here*, then go on.\n").value) "the disk edit reaches the database"

  -- The same file changed in both places is a conflict: nothing is overwritten.
  IO.FS.writeFile (site / "notes.txt") "changed on disk\n"
  replaceText root "notes.txt" "changed in the app again\n"
  let before ← Version.current root
  let r ← Files.sync root site "me"
  check (r.conflicts == #["notes.txt"] && r.committed.isNone) s!"conflict: {repr r}"
  check ((← IO.FS.readFile (site / "notes.txt")) == "changed on disk\n") "the disk copy is kept"
  check ((← Version.current root).id == before.id) "the database copy is kept"
  -- Resolve it by taking the database's text, then sync again.
  IO.FS.writeFile (site / "notes.txt") "changed in the app again\n"
  let r ← Files.sync root site "me"
  check r.conflicts.isEmpty "resolved"

  -- Deleting on disk removes the pointer; deleting in the database removes the file.
  IO.FS.removeFile (site / "guides" / "start.md")
  discard <| Files.sync root site "me"
  check (!(← Files.pointersOf (← Version.current root)).contains "guides/start.md") "deleted on disk"
  let head ← Version.current root
  let tx : Transaction := { base := head.id, message := "Remove", changes := #[], moves := some #[(⟨Files.scope, "notes.txt", none⟩ : Move)] }
  let .ok _ ← publish root "app" tx
    | throw (IO.userError "refused")
  let r ← Files.sync root site "me"
  check (r.removed == #["notes.txt"] && !(← (site / "notes.txt").pathExists)) "deleted in the database"

  -- A fresh working copy from the database has the same bytes.
  let copy := root / "copy"
  IO.FS.createDirAll copy
  IO.FS.writeFile (root / ".pudding" / "files-synced") (emptyId ++ "\n")
  discard <| Files.sync root copy "me"
  check ((← IO.FS.readFile (copy / "todo.md")) == (← IO.FS.readFile (site / "todo.md"))) "checkout is exact"
  IO.println "files tests passed"
