import PuddingCore.HostState
import PuddingCore.Plugins
import PuddingCore.Choice
import PuddingDB.Socket
import PuddingCore.Api
import PuddingCore.UI
import PuddingCore.Markdown
import PuddingCore.Outline
import PuddingCore.Text
import PuddingCore.Templates

namespace Pudding

/-- Records which pages came from Markdown, so a later import can replace them. -/
structure ImportIndex where
  paths : Array String
  deriving PuddingDB.Encode, PuddingDB.Decode

private def importScope := "import"

/-- Read a Markdown source tree into typed pages with expanded templates. -/
partial def importDocs (root : System.FilePath) : IO PuddingDB.Store := do
  let settings ← Templates.readSettings root
  let pages ← walk settings #[] "."
  let mut db := PuddingDB.Store.empty
  let mut seen : Std.HashSet String := {}
  for page in pages do
    if seen.contains page.path then throw (IO.userError s!"duplicate page path {page.path}")
    seen := seen.insert page.path
    db ← IO.ofExcept (db.insert page PuddingDB.publicScope)
  return db
where
  walk (settings : Templates.Settings) (pages : Array Page) (dir : System.FilePath) : IO (Array Page) := do
    let mut pages := pages
    let entries := (← (root / dir).readDir).qsort (fun a b => a.fileName < b.fileName)
    for entry in entries do
      if entry.fileName.startsWith "." then continue
      if dir == "." && (entry.fileName == "dist" || entry.fileName == "static") then continue
      let rel := if dir == "." then System.FilePath.mk entry.fileName else dir / entry.fileName
      let kind := (← entry.path.symlinkMetadata).type
      if kind == .dir then
        pages ← walk settings pages rel
      else if kind == .file && (entry.fileName.endsWith ".md" || entry.fileName.endsWith ".md.tpl") then
        let template := rel.toString.endsWith ".tpl"
        let path := if template then (rel.toString.dropEnd 4).toString else rel.toString
        let raw ← IO.FS.readFile entry.path
        let source ← if template then IO.ofExcept (Templates.expand rel.toString raw settings) else pure raw
        let fallback := match settings["title"]? with
          | some (.scalar value) => value.content
          | _ => path
        pages := pages.push (← IO.ofExcept (Markdown.importPage path source fallback))
    return pages

def databasePath := PuddingDB.History.currentPath

structure Workspace where
  base : String
  stored : PuddingDB.Store
  initialized : Bool
  client : Option PuddingDB.Socket.Client

def checkout (root : System.FilePath) : IO Workspace := do
  if let some c ← PuddingDB.Socket.configured then
    let view ← c.checkout
    let data ← IO.ofExcept (PuddingDB.History.applyChanges .empty view.changes)
    return ⟨view.id, data, view.parent.isSome || !data.isEmpty, some c⟩
  let head ← PuddingDB.History.Version.current root
  let state ← head.state
  return ⟨head.id, state, head.commit.isSome, none⟩

def Workspace.publish (w : Workspace) (root : System.FilePath) (next : PuddingDB.Store)
    (author message : String) : IO (Except String String) := do
  let tx := { base := w.base, strict := some true, changes := PuddingDB.History.diff w.stored next, message }
  if let some c := w.client then return ← c.commit tx
  return (← PuddingDB.History.publish root author tx).mapError (fun e => s!"Commit refused: {repr e}")

private def importSnapshot (root : System.FilePath) (old : PuddingDB.Store) : IO PuddingDB.Store := do
  let fresh ← importDocs root
  let pages ← IO.ofExcept (fresh.query Page PuddingDB.publicScope)
  let previous ← IO.ofExcept (old.query ImportIndex importScope)
  let owned := previous.foldl (fun acc entry => acc ++ entry.paths) #[]
  let mut merged := previous.foldl (fun db entry => db.eraseValue importScope (PuddingDB.encode entry)) old
  let mut paths : Std.HashSet String := {}
  for page in ← IO.ofExcept (old.query Page PuddingDB.publicScope) do
    if owned.contains page.path then
      merged := merged.eraseValue PuddingDB.publicScope (PuddingDB.encode page)
    else paths := paths.insert page.path
  for page in pages do
    if paths.contains page.path then throw (IO.userError s!"duplicate page path {page.path}")
    paths := paths.insert page.path
    merged ← IO.ofExcept (merged.insert page PuddingDB.publicScope)
  IO.ofExcept (merged.insert (ImportIndex.mk (pages.map (·.path))) importScope)

def importSite (root : System.FilePath) : IO Unit := do
  let w ← checkout root
  let next ← importSnapshot root w.stored
  discard <| IO.ofExcept (← w.publish root next "local:import" "Import Markdown")

def Workspace.context (w : Workspace) (root : System.FilePath) : IO PuddingDB.Store :=
  if w.initialized then pure w.stored else importSnapshot root w.stored

def siteContext (root : System.FilePath) : IO PuddingDB.Store := do
  (← checkout root).context root

/-- Export to a new directory to avoid overwriting source templates or user files. -/
def exportSite (root destination : System.FilePath) : IO Nat := do
  let db ← siteContext root
  let pages ← IO.ofExcept (db.query Page PuddingDB.publicScope)
  IO.FS.createDir destination
  try
    for page in pages do
      let path := destination / (← IO.ofExcept page.checkedPath).withExtension "md"
      if let some parent := path.parent then IO.FS.createDirAll parent
      let file ← IO.FS.Handle.mk path .writeNew
      file.putStr (Markdown.exportPage page)
    return pages.size
  catch err =>
    IO.FS.removeDirAll destination
    throw err

def readResponse (root : System.FilePath) : IO API.SiteResponse := do
  IO.ofExcept (API.siteResponse (← siteContext root))

def buildSite (root : System.FilePath) : IO Nat := do
  UI.publish root (← readResponse root)

end Pudding
