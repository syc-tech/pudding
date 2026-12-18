import PuddingCore.HtmlFormat
import PuddingCore.MarkdownFormat
import PuddingCore.YamlFormat
import PuddingCore.LeanFormat
import PuddingCore.LatexFormat
import PuddingDB.History
import PuddingCore.Auth

/-! Files kept in the database, like a Git repository with a working copy. Each file is a pointer in the
`files` scope, named by its path. The pointer's target is the file's parsed tree, which queries see, and
its layout is the spelling the tree does not record. Printing them gives the file back byte for byte.

`sync` commits the files changed on disk since the last sync, merged with changes made in the database
meanwhile, and then writes the database's changes to disk. A file changed in both places is a conflict:
neither copy is overwritten. -/

namespace Pudding.Files
open PuddingDB PuddingDB.History PuddingDB.Repo

def scope := "files"

/-- How one kind of file is stored. Reading and writing can need IO, as Lean files need their imports. -/
structure Kind where
  name : String
  /-- Read a file, given its project directory and its path. -/
  read : System.FilePath → String → String → IO Target
  write : System.FilePath → String → Target → IO (Option String)

/-- A file format, stored with its layout as the pointer's layout. -/
def Kind.ofFormat [Encode L] [Decode L] (name : String) (f : Format Value L) : Kind where
  name := name
  read _ _ s := let (v, l) := f.parse s; return { value := v, layout := some (encode l) }
  write _ _ t := return do
    let l ← (decode (← t.layout) : Except String L).toOption
    f.print t.value l

def html : Kind := .ofFormat "html" HtmlFormat.format
def markdown : Kind := .ofFormat "markdown" MarkdownFormat.format
def yaml : Kind := .ofFormat "yaml" YamlFormat.format
def latex : Kind := .ofFormat "latex" LatexFormat.format

/-- Any other text file is one string. -/
def text : Kind where
  name := "text"
  read _ _ s := return { value := .str s }
  write _ _ t := return match t.value, t.layout with
    | .str s, none => some s
    | _, _ => none

/-- Lean files, as syntax trees read with their imports. -/
def lean : Kind where
  name := "lean"
  read project path s := do
    let (v, l) ← LeanFormat.read project path s
    return { value := v, layout := l.map encode }
  write project path t := do
    let l ← match t.layout with
      | some l => match (decode l : Except String MarkdownFormat.Layout) with
        | .ok l => pure (some l)
        | .error _ => return none
      | none => pure none
    LeanFormat.write project path t.value l

def kindOf (path : String) : Kind :=
  if path.endsWith ".md" || path.endsWith ".md.tpl" || path.endsWith ".markdown" then markdown
  else if path.toLower.endsWith ".html" || path.toLower.endsWith ".htm" then html
  else if path.endsWith ".yml" || path.endsWith ".yaml" then yaml
  else if path.endsWith ".lean" then lean
  else if path.endsWith ".tex" then latex
  else text

/-- Names that are never part of the working copy. -/
def ignored (name : String) : Bool :=
  name.startsWith "." || name == "dist" || name == "node_modules"

/-- The text files under `dir`, by path relative to it. Files that are not UTF-8 are skipped. -/
partial def readTree (dir : System.FilePath) : IO (Array (String × String) × Array String) := do
  let mut files := #[]
  let mut skipped := #[]
  let mut pending : Array String := #[""]
  while !pending.isEmpty do
    let rel := pending.back!
    pending := pending.pop
    let path := if rel.isEmpty then dir else dir / rel
    for entry in (← path.readDir).qsort (fun a b => a.fileName < b.fileName) do
      if ignored entry.fileName then continue
      let child := if rel.isEmpty then entry.fileName else rel ++ "/" ++ entry.fileName
      match (← entry.path.symlinkMetadata).type with
      | .dir => pending := pending.push child
      | .file =>
        match String.fromUTF8? (← IO.FS.readBinFile entry.path) with
        | some s => files := files.push (child, s)
        | none => skipped := skipped.push child
      | _ => pure ()
  return (files.qsort (·.1 < ·.1), skipped)

/-- The version the working copy was last synced with. -/
def recordPath (root : System.FilePath) := root / ".pudding" / "files-synced"

def synced (root : System.FilePath) : IO String := do
  let path := recordPath root
  if ← path.pathExists then return (← IO.FS.readFile path).trimAscii.toString else return emptyId

def setSynced (root : System.FilePath) (id : String) : IO Unit := do
  IO.FS.createDirAll (root / ".pudding")
  let tmp := (recordPath root).addExtension "tmp"
  IO.FS.writeFile tmp (id ++ "\n")
  IO.FS.rename tmp (recordPath root)

def pointersOf (v : Version) : IO (Std.HashMap String Target) := do
  match v.log, v.commit with
  | some log, some commit => return Std.HashMap.ofList (← Repo.pointers log commit scope).toList
  | _, _ => return {}

structure Report where
  committed : Option String := none
  written : Array String := #[]
  removed : Array String := #[]
  conflicts : Array String := #[]
  skipped : Array String := #[]
  deriving Repr

/-- Commit what changed on disk since the last sync, then write what changed in the database. -/
def sync (root dir : System.FilePath) (owner : Auth.Owner) (message := "Sync files") : IO Report := do
  let author := owner.name
  let baseId ← synced root
  let head ← Version.current root
  let some base ← head.find? baseId | throw (IO.userError s!"the last synced version {baseId} is missing")
  let before ← pointersOf base
  let (disk, skipped) ← readTree dir
  -- A file that prints the same as its stored version has not changed, so it is not parsed again.
  let mut parsed : Array (String × Target) := #[]
  for (p, text) in disk do
    let kind := kindOf p
    let same ← match before.get? p with
      | some t => pure ((← kind.write dir p t) == some text)
      | none => pure false
    parsed := parsed.push (p, ← if same then pure (before.get! p) else kind.read dir p text)
  let onDisk := Std.HashMap.ofList parsed.toList
  -- Files changed on disk since the last sync.
  let mut moves : Array Move := #[]
  for (path, t) in onDisk.toList do
    if before.get? path != some t then moves := moves.push { scope, name := path, target := some t }
  for (path, _) in before.toList do
    unless onDisk.contains path do moves := moves.push { scope, name := path, target := none }
  let mut report : Report := { skipped }
  let mut headNow := head
  if !moves.isEmpty then
    match ← publish root author { base := baseId, message, changes := #[], moves := some moves } with
    | .ok id =>
      report := { report with committed := some id }
      headNow ← Version.current root
    | .error (.conflict _ _) =>
      -- Report each file changed both on disk and in the database, and change nothing.
      let now ← pointersOf head
      let conflicts := moves.filterMap fun m =>
        let disk := m.target
        let was := before.get? m.name
        let db := now.get? m.name
        if db != was && db != disk then some m.name else none
      return { report with conflicts }
    | .error e => throw (IO.userError s!"the files could not be committed: {repr e}")
  -- Write the database's changes to disk.
  let after ← pointersOf headNow
  for (path, t) in after.toList.toArray.qsort (·.1 < ·.1) do
    if onDisk.get? path == some t then continue
    let some contents ← (kindOf path).write dir path t
      | throw (IO.userError s!"{path} cannot be written as a {(kindOf path).name} file")
    let file := dir / path
    if let some parent := file.parent then IO.FS.createDirAll parent
    IO.FS.writeFile file contents
    report := { report with written := report.written.push path }
  for (path, _) in onDisk.toList do
    unless after.contains path do
      IO.FS.removeFile (dir / path)
      report := { report with removed := report.removed.push path }
  setSynced root headNow.id
  return report

end Pudding.Files
