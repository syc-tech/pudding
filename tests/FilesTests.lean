import PuddingCore.Files
import PuddingDB.Service
open Pudding PuddingDB PuddingDB.History PuddingDB.Repo

/-- The application's type. It knows nothing about Markdown. -/
structure Todo where
  done : Bool
  title : Array Inline
  deriving Encode, Decode, BEq

@[instance_reducible] def todoSchema : HasSchema Todo := by pudding_schema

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
  let tx : Transaction := { base := head.id, message := "Edit", changes := #[], moves := some #[(⟨Files.scope, path, some (← Files.text.read "." path text)⟩ : Move)] }
  let .ok _ ← publish root "app" tx
    | throw (IO.userError "the app's commit was refused")

/-- Rename every use of a name in a syntax tree. -/
partial def rename (old new : String) : Value → Value
  | .ctor "Lean.ident" #[("name", .str n)] => .ctor "Lean.ident" #[("name", .str (if n == old then new else n))]
  | .ctor k args => .ctor k (args.map fun (a, v) => (a, rename old new v))
  | .seq xs => .seq (xs.map (rename old new))
  | v => v

partial def kinds : Value → Array String
  | .ctor k args => #[k] ++ args.foldl (fun acc (_, v) => acc ++ kinds v) #[]
  | .seq xs => xs.foldl (fun acc v => acc ++ kinds v) #[]
  | _ => #[]

/-- A Lean file is stored as its syntax tree; renaming a definition in the database renames it on disk. -/
def leanFiles (root site : System.FilePath) : IO Unit := do
  let source := "/-- The answer. -/\ndef answer := 42\n\n-- Checked by `rfl`.\ntheorem answer_eq : answer = 42 := rfl\n"
  IO.FS.writeFile (site / "Answer.lean") source
  discard <| Files.sync root site (Auth.Owner.commandLine "me")
  let head ← Version.current root
  let some t ← head.pointer? Files.scope "Answer.lean" | throw (IO.userError "not stored")
  check ((kinds t.value).contains "Lean.Parser.Command.theorem") s!"stored as a syntax tree: {(kinds t.value).take 5}"
  check t.layout.isSome "with its layout"
  let renamed := rename "answer" "result" t.value
  let move : Move := ⟨Files.scope, "Answer.lean", some { t with value := renamed }⟩
  let tx : Transaction := { base := head.id, message := "Rename", changes := #[], moves := some #[move] }
  let .ok _ ← publish root "app" tx | throw (IO.userError "refused")
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.written == #["Answer.lean"]) s!"written: {repr r}"
  check ((← IO.FS.readFile (site / "Answer.lean")) ==
    "/-- The answer. -/\ndef result := 42\n\n-- Checked by `rfl`.\ntheorem answer_eq : result = 42 := rfl\n")
    s!"renamed on disk: {← IO.FS.readFile (site / "Answer.lean")}"

/-- Through the server: register the rule as data, query `Todo`s, write one back, sync to disk. -/
def serverTranslates (root site : System.FilePath) : IO Unit := do
  discard <| Pudding.Auth.addUser root "boss" .admin "correct horse battery"
  let .success _ token ← Pudding.Auth.login root "boss" "correct horse battery" | throw (IO.userError "login")
  let call := fun (fields : List (String × Lean.Json)) => Service.handle root (Lean.Json.mkObj (("token", Lean.toJson token) :: fields))
  IO.FS.writeFile (site / "todo.md") "# Week\n\n* [ ] buy  milk\n* [x] call _Ada_\n\nNotes.\n"
  discard <| Files.sync root site (Auth.Owner.commandLine "me")
  let head ← Version.current root
  let ruleMove : Move := ⟨Translate.scope, "markdown-todo", some { value := encode todoRule }⟩
  let tx : Transaction := { base := head.id, message := "Add a rule", changes := #[], moves := some #[ruleMove] }
  let .ok _ ← publish root "admin" tx | throw (IO.userError "rule refused")
  -- A type query for `Todo` finds the Markdown task items.
  let schema := Lean.toJson todoSchema.schema
  let reply ← call [("op", "query"), ("language", "type"), ("spec", schema), ("origins", true)]
  let rows ← IO.ofExcept (reply.getObjValAs? (Array Value) "rows")
  let todos ← IO.ofExcept (rows.mapM fun v => (decode v : Except String Todo))
  check (todos.size == 2 && todos.any (·.title == #[.text "call ", .emphasis #[.text "Ada"]]))
    s!"type query: {reply.compress}"
  -- SQL sees them too.
  let reply ← call [("op", "query"), ("language", "sql"), ("spec", "select .title from Todo where .done = true"),
    ("aliases", Lean.toJson [("Todo", todoSchema.schema)])]
  check ((reply.getObjValAs? (Array Lean.Json) "rows").toOption.map (·.size) == some 1) s!"sql: {reply.compress}"
  -- Write the first one back as done, through the server.
  let found ← IO.ofExcept ((← call [("op", "query"), ("language", "type"), ("spec", schema), ("origins", true)]).getObjValAs?
    (Array Lean.Json) "origins")
  let some first := found.find? fun o => (o.getObjValAs? Value "value").toOption.bind (fun v => (decode v : Except String Todo).toOption)
      |>.any (!·.done) | throw (IO.userError "no open todo")
  let origin ← IO.ofExcept (first.getObjVal? "origin")
  let head ← Version.current root
  let done := encode ({ done := true, title := #[.text "buy oat milk"] } : Todo)
  let reply ← call [("op", "put"), ("base", Lean.toJson head.id), ("origin", origin), ("value", Lean.toJson done)]
  check (reply.getObjValAs? String "id").isOk s!"put: {reply.compress}"
  -- The file on disk changes in one line.
  discard <| Files.sync root site (Auth.Owner.commandLine "me")
  check ((← IO.FS.readFile (site / "todo.md")) == "# Week\n\n* [x] buy oat milk\n* [x] call _Ada_\n\nNotes.\n")
    "the write reaches the file"
  -- A value of another shape is refused.
  let head ← Version.current root
  let reply ← call [("op", "put"), ("base", Lean.toJson head.id), ("origin", origin), ("value", Lean.toJson (encode "x"))]
  check ((reply.getObjValAs? String "error").toOption == some "rejected") "a wrong shape is refused"

def main : IO Unit := IO.FS.withTempDir fun root => do
  let site := root / "site"
  IO.FS.createDirAll (site / "guides")
  let todo := "# Week\n\n* [ ] buy  milk\n* [ ] call _Ada_\n\nNotes   stay   as they are.\n"
  IO.FS.writeFile (site / "todo.md") todo
  IO.FS.writeFile (site / "guides" / "start.md") "Start *here*.\n"
  IO.FS.writeFile (site / "notes.txt") "plain\ntext\n"
  IO.FS.writeFile (site / "site.yml") "# The site\ntitle:  Pudding   # name\npages:\n  - index\n"
  IO.FS.writeFile (site / ".hidden") "never stored"
  IO.FS.writeBinFile (site / "image.bin") (ByteArray.mk #[0xff, 0xfe, 0x00])

  -- The first sync stores every text file.
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.committed.isSome && r.written.isEmpty && r.skipped == #["image.bin"]) s!"first sync: {repr r}"
  let head ← Version.current root
  let stored ← Files.pointersOf head
  check (stored.size == 4 && stored.contains "guides/start.md") "four files are stored"
  check (((stored.get? "site.yml").map (·.value)) == some (.ctor "Yaml.map" #[("pages", .seq #[.str "index"]), ("title", .str "Pudding")]))
    "a YAML file is stored as its value"
  check ((stored.get? "todo.md").map (·.value) == some (← Files.markdown.read site "todo.md" todo).value)
    "a Markdown file is stored as its blocks"

  -- Nothing changed, so nothing is committed.
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.committed.isNone && r.written.isEmpty) "a second sync changes nothing"

  -- An application changes a file in the database; the file on disk changes in one line.
  markDone root "todo.md"
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.written == #["todo.md"]) s!"the changed file is written: {repr r}"
  check ((← IO.FS.readFile (site / "todo.md")) ==
    "# Week\n\n* [x] buy  milk\n* [ ] call _Ada_\n\nNotes   stay   as they are.\n") "the layout is kept"

  -- Edits on disk and in the database to different files merge.
  IO.FS.writeFile (site / "guides" / "start.md") "Start *here*, then go on.\n"
  replaceText root "notes.txt" "changed in the app\n"
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.committed.isSome && r.written == #["notes.txt"]) s!"edits in both places merge: {repr r}"
  check ((← IO.FS.readFile (site / "notes.txt")) == "changed in the app\n") "the app's edit reaches the disk"
  check (((← Files.pointersOf (← Version.current root)).get? "guides/start.md").map (·.value) ==
    some (← Files.markdown.read site "" "Start *here*, then go on.\n").value) "the disk edit reaches the database"

  -- The same file changed in both places is a conflict: nothing is overwritten.
  IO.FS.writeFile (site / "notes.txt") "changed on disk\n"
  replaceText root "notes.txt" "changed in the app again\n"
  let before ← Version.current root
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.conflicts == #["notes.txt"] && r.committed.isNone) s!"conflict: {repr r}"
  check ((← IO.FS.readFile (site / "notes.txt")) == "changed on disk\n") "the disk copy is kept"
  check ((← Version.current root).id == before.id) "the database copy is kept"
  -- Resolve it by taking the database's text, then sync again.
  IO.FS.writeFile (site / "notes.txt") "changed in the app again\n"
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check r.conflicts.isEmpty "resolved"

  -- Deleting on disk removes the pointer; deleting in the database removes the file.
  IO.FS.removeFile (site / "guides" / "start.md")
  discard <| Files.sync root site (Auth.Owner.commandLine "me")
  check (!(← Files.pointersOf (← Version.current root)).contains "guides/start.md") "deleted on disk"
  let head ← Version.current root
  let tx : Transaction := { base := head.id, message := "Remove", changes := #[], moves := some #[(⟨Files.scope, "notes.txt", none⟩ : Move)] }
  let .ok _ ← publish root "app" tx
    | throw (IO.userError "refused")
  let r ← Files.sync root site (Auth.Owner.commandLine "me")
  check (r.removed == #["notes.txt"] && !(← (site / "notes.txt").pathExists)) "deleted in the database"

  -- A fresh working copy from the database has the same bytes.
  let copy := root / "copy"
  IO.FS.createDirAll copy
  IO.FS.writeFile (root / ".pudding" / "files-synced") (emptyId ++ "\n")
  discard <| Files.sync root copy (Auth.Owner.commandLine "me")
  check ((← IO.FS.readFile (copy / "todo.md")) == (← IO.FS.readFile (site / "todo.md"))) "checkout is exact"
  serverTranslates root site
  leanFiles root site
  IO.println "files tests passed"
