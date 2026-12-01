import PuddingCore
import PuddingCore.PluginHTTP
import PuddingCore.AuthCLI

private def renderResponse (root : System.FilePath) (json : String) : IO Unit := do
  let response ← IO.ofExcept (Lean.Json.parse json >>= Lean.fromJson?)
  let count ← Pudding.UI.publish root response
  IO.println s!"Rendered {count} page(s) to dist/"

def Pudding.runCLI (args : List String) (registry : Plugins.Registry names) : IO Unit := do
  let root ← IO.currentDir
  match args with
  | [] =>
    let rawPort := (← IO.getEnv "PUDDING_PORT").getD "8080"
    let some port := rawPort.toNat? | throw (IO.userError "invalid PUDDING_PORT")
    unless port ≤ 65535 do throw (IO.userError "invalid PUDDING_PORT")
    Pudding.Web.serve root (Pudding.readResponse root) port.toUInt16 (Web.pluginEndpoints root registry)
  | "user" :: cmd => Pudding.Auth.manage root cmd
  | ["render"] =>
    let count ← Pudding.buildSite root
    IO.println s!"Rendered {count} page(s) to dist/"
  | ["api"] =>
    IO.println (Lean.toJson (← Pudding.readResponse root)).compress
  | ["ui"] => renderResponse root (← (← IO.getStdin).readToEnd)
  | ["ui", path] => renderResponse root (← IO.FS.readFile path)
  | ["import"] =>
    Pudding.importSite root
    IO.println "Committed Markdown import"
  | ["migrate"] =>
    IO.println s!"Converted and checked {← PuddingDB.History.migrate root} commit(s). The old files are unchanged."
  | ["export", destination] =>
    let count ← Pudding.exportSite root destination
    IO.println s!"Exported {count} Markdown page(s) to {destination}"
  | _ => throw (IO.userError "usage: pudding [user ... | api | ui [RESPONSE.json] | render | import | migrate | export NEW_DIRECTORY]")
