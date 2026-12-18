import PuddingCore
import PuddingCore.PluginHTTP
import PuddingCore.AuthCLI
import PuddingCore.Files
import PuddingCore.EditorHTTP
import PuddingCore.CateyeHTTP

private def renderResponse (root : System.FilePath) (json : String) : IO Unit := do
  let response ← IO.ofExcept (Lean.Json.parse json >>= Lean.fromJson?)
  let count ← Pudding.UI.publish root response
  IO.println s!"Rendered {count} page(s) to dist/"

def Pudding.runCLI (args : List String) (registry : Plugins.Registry names) : IO Unit := do
  let root ← IO.currentDir
  match args with
  | ["dev"] | ["build"] =>
      let cmd := args.head!
      unless ← (root / "site/site.json").pathExists do
        throw (IO.userError "run pudding dev or build in a Pudding blog directory")
      let child ← IO.Process.spawn {cmd := "npm", args := #["run", cmd]}
      unless (← child.wait) == 0 do throw (IO.userError s!"blog {cmd} failed")
      return
  | [] =>
    let rawPort := (← IO.getEnv "PUDDING_PORT").getD "8080"
    let some port := rawPort.toNat? | throw (IO.userError "invalid PUDDING_PORT")
    unless port ≤ 65535 do throw (IO.userError "invalid PUDDING_PORT")
    -- Changed rows of open notebooks are saved in the background.
    discard <| IO.asTask (Pudding.Editor.saver root) .dedicated
    let endpoints : Web.Endpoint := fun parts req => do
      if let some reply ← Pudding.Editor.endpoint root parts req then return some reply
      if let some reply ← Pudding.Diagrams.endpoint root parts req then return some reply
      Web.pluginEndpoints root registry parts req
    Pudding.Web.serve root (Pudding.readResponse root) port.toUInt16 (Web.withCors endpoints)
  | "user" :: cmd => Pudding.Auth.manage root cmd
  | ["socket"] => IO.println (if ← Pudding.Auth.socketOpen root then "open to everyone" else "administrators only")
  | ["socket", "open"] => IO.ofExcept ((← Pudding.Auth.setSocketOpen root "local:user" true).mapError IO.userError)
  | ["socket", "close"] => IO.ofExcept ((← Pudding.Auth.setSocketOpen root "local:user" false).mapError IO.userError)
  | ["render"] =>
    let count ← Pudding.buildSite root
    IO.println s!"Rendered {count} page(s) to dist/"
  | ["api"] =>
    IO.println (Lean.toJson (← Pudding.readResponse root)).compress
  | ["ui"] => renderResponse root (← (← IO.getStdin).readToEnd)
  | ["ui", path] => renderResponse root (← IO.FS.readFile path)
  | ["import"] =>
    Pudding.importSite root (Pudding.Auth.Owner.commandLine "local:import")
    IO.println "Committed Markdown import"
  | "files" :: "sync" :: rest =>
    let dir := match rest with | [d] => System.FilePath.mk d | _ => root
    let r ← Pudding.Files.sync root dir (Pudding.Auth.Owner.commandLine "local:files")
    if let some id := r.committed then IO.println s!"Committed {id}"
    for p in r.written do IO.println s!"wrote {p}"
    for p in r.removed do IO.println s!"removed {p}"
    for p in r.skipped do IO.println s!"skipped {p} (not UTF-8 text)"
    unless r.conflicts.isEmpty do
      for p in r.conflicts do IO.eprintln s!"conflict: {p} changed on disk and in the database"
      throw (IO.userError "nothing was synced; make the conflicting files match one side, then sync again")
  | ["migrate"] =>
    if let some count ← Pudding.Auth.migrate root then
      IO.println s!"Moved {count} account(s) into their own database, and checked them. The old file is kept as .pudding/auth/accounts.json.migrated, with the old password verifiers in it; delete it when you no longer need it."
    if let some (format, count) ← PuddingDB.History.upgrade root then
      IO.println s!"Upgraded {count} commit(s) from format {format}, and checked every version. The original is kept as .pudding/store.pudding.format{format}."
    else if ← (PuddingDB.History.currentPath root).pathExists then
      IO.println "The database is already in the current format."
    else
      IO.println s!"Converted and checked {← PuddingDB.History.migrate root} commit(s). The old files are unchanged."
  | ["export", destination] =>
    let count ← Pudding.exportSite root destination
    IO.println s!"Exported {count} Markdown page(s) to {destination}"
  | _ => throw (IO.userError "usage: pudding [dev | build | user ... | socket [open | close] | api | ui [RESPONSE.json] | render | import | files sync [DIR] | migrate | export NEW_DIRECTORY]")
