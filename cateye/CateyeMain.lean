import Lean
import Lake
import Lake.Load
import Cateye.Viewer

private def bundledDemos : String := Cateye.Viewer.demos
private def server : String := include_str "web/server.py"

private def run (cmd : String) (args : Array String) : IO Unit := do
  let result ← IO.Process.output {cmd, args}
  IO.print result.stdout
  IO.eprint result.stderr
  unless result.exitCode == 0 do
    throw (IO.userError s!"{cmd} failed (exit {result.exitCode})")

private def validName (s : String) : Bool :=
  !s.isEmpty && (s.splitOn ".").all (fun part =>
    !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_' || c == '\''))

private structure DemoSpec where
  scope : String
  title : String
  description : String
  slug : String

private def demos : Array DemoSpec := #[
  ⟨"Demos.InventoryLens", "Lens · Inventory", "Update inventory quantity while preserving SKU and reservations. Collapse the quantity lens and follow the delivery and dispatch arrows across its boundary.", "inventory-lens"⟩,
  ⟨"Demos.Lens", "Lens · Nested profile", "Read and update a city inside an account through a composed lens. Three lens witnesses prove get-put, put-get, and put-put. Hold a Lens region label to collapse it; click the resulting node to reopen it.", "lens"⟩,
  ⟨"Demo", "Requests & proofs", "Explore constructors, nested payloads, and yellow arrows that depend on sorry.", "requests"⟩,
  ⟨"Demos.Product", "Set · Product", "A has 2 elements and B has 3. Their product A × B contains all 6 pairs. Follow the projections and the unique pairing map from X; enter the product to inspect its two fields.", "product"⟩,
  ⟨"Demos.Coproduct", "Set · Coproduct", "A + B is a tagged disjoint union with 2 + 3 = 5 elements. Follow the injections and the unique copairing map to Z. Enter either constructor to inspect its payload.", "coproduct"⟩,
  ⟨"Demos.Exponential", "Set · Exponential", "B^A is the full function set: 3² = 9 functions. A two-output table represents each function. Explore evaluation, the curried sample map Λf, and the evaluation triangle. The checked laws establish the function-space correspondence and curry/uncurry inverses.", "exponential"⟩,
  ⟨"Demos.Euclid", "Library · Euclidean algorithm", "Functions between infinite types, with commuting laws proved by Lean’s original Euclidean algorithm and gcd theorems. Three structural levels are shown; deeper internals remain collapsed.", "euclid"⟩
]

/-- Ask Lake for the current package's modules; do not guess namespaces or inspect dependencies. -/
private def discoverProject : IO (String × Array String) := do
  let (elan, lean, lake) ← Lake.findInstall?
  let some lean := lean | throw (IO.userError "Could not locate the Lean installation")
  let some lake := lake | throw (IO.userError "Could not locate the Lake installation")
  let environment ← (Lake.Env.compute lake lean elan).toIO IO.userError
  let some workspace ← (Lake.loadWorkspaceRoot {lakeEnv := environment, wsDir := ← IO.currentDir}).toBaseIO
    | throw (IO.userError "Run cateye from a Lean project containing lakefile.toml or lakefile.lean")
  let root := workspace.root
  -- Cateye is part of the Pudding package. Its own libraries stay out of the project view.
  let own (name : Lean.Name) : Bool := name == `Cateye || name == `CateyeDemos
  let mut modules : Array String := #[]
  for lib in root.leanLibs do
    if own lib.name then continue
    let discovered ← IO.mkRef (← lib.getModuleArray)
    for libRoot in lib.config.roots do
      -- A root that is a single file has no folder of submodules.
      try
        (Lake.Glob.submodules libRoot).forEachModuleIn lib.srcDir fun name => do
          if lib.isBuildableModule name then discovered.modify (·.push {lib, name})
      catch _ => pure ()
    for mod in (← discovered.get) do
      unless modules.contains mod.name.toString do modules := modules.push mod.name.toString
  -- Each program's root module defines `main`, so two of them cannot be imported together.
  if root.leanExes.size == 1 then
    for exe in root.leanExes do
      let name := exe.root.name.toString
      unless modules.contains name do modules := modules.push name
  if modules.isEmpty then throw (IO.userError "The current package has no Lean library or executable modules. Pass MODULE NAMESPACE explicitly.")
  return (root.baseName.toString, modules)

def main (args : List String) : IO UInt32 := do
  let theoremMode := args.contains "--theorem"
  let args := args.filter (· != "--theorem")
  let serve := args.contains "--serve"
  let args := args.filter (· != "--serve")
  if args == ["--help"] then
    IO.println "Usage: lake exe cateye [--output DIRECTORY] [--serve] (current project)\n       lake exe cateye MODULE NAMESPACE [--output DIRECTORY] [--serve]\n       lake exe cateye --theorem MODULE THEOREM [--output DIRECTORY] [--serve]\n       lake exe cateye --demos [--output DIRECTORY] [--serve]\nBuilds MODULE and exports a standalone local HTML graph. Default output: .cateye. --serve uses Python 3 on localhost:8765."
    return 0
  let (mod, scope, output, gallery, project) ← match args with
    | [] => pure ("", "", ".cateye", false, true)
    | ["--output", output] => pure ("", "", output, false, true)
    | [mod, scope] => pure (mod, scope, ".cateye", false, false)
    | [mod, scope, "--output", output] => pure (mod, scope, output, false, false)
    | ["--demos"] => pure ("Demos", "Demo", ".cateye", true, false)
    | ["--demos", "--output", output] => pure ("Demos", "Demo", output, true, false)
    | _ => IO.eprintln "Expected MODULE NAMESPACE [--output DIRECTORY]. Try --help." *> pure ("", "", "", false, false)
  unless project || (validName mod && validName scope) do
    IO.eprintln "Module and namespace must be dotted Lean identifiers."
    return 1
  if theoremMode && (project || gallery) then
    IO.eprintln "--theorem requires MODULE THEOREM."
    return 1
  try
    let (projectName, projectModules) ← if project then discoverProject else pure ("", #[])
    let imports := if project then projectModules else #[mod]
    run "lake" (#["build", "Cateye"] ++ imports.map ("+" ++ ·))
    IO.FS.createDirAll output
    let specs := if gallery then demos else #[DemoSpec.mk scope scope "" "graph"]
    let exports := if project then #[s!"#cateye_modules [{String.intercalate ", " imports.toList}] to {repr ((System.FilePath.mk output / "graph.json").toString)}"] else specs.map fun spec =>
      let path := (System.FilePath.mk output / s!"{spec.slug}.json").toString
      if theoremMode then s!"#cateye_theorem {spec.scope} to {repr path}" else s!"#cateye {spec.scope} to {repr path}"
    IO.FS.withTempFile fun handle path => do
      handle.putStr ("import Cateye\n" ++ String.intercalate "\n" (imports.toList.map ("import " ++ ·)) ++ "\n" ++ String.intercalate "\n" exports.toList ++ "\n")
      handle.flush
      run "lake" #["env", "lean", path.toString]
    let json ← if gallery then do
      let mut entries ← specs.mapM fun spec => do
        let content ← IO.FS.readFile (System.FilePath.mk output / s!"{spec.slug}.json")
        let graph ← match Lean.Json.parse content with
          | .ok graph => pure graph
          | .error message => throw (IO.userError message)
        return Lean.Json.mkObj [("id", Lean.toJson spec.slug), ("title", Lean.toJson spec.title),
          ("description", Lean.toJson spec.description), ("graph", graph)]
      -- Optional-library demos ship as previously verified snapshots. Regenerating
      -- the core gallery must preserve them without adding their dependencies.
      let stored ← match Lean.Json.parse bundledDemos with
        | .ok value => pure value
        | .error error => throw (IO.userError error)
      let snapshots := ((stored.getObjVal? "demos").toOption.bind (fun v => v.getArr?.toOption)).getD #[]
      for snapshot in snapshots do
        let id := ((snapshot.getObjVal? "id").toOption.bind (fun v => v.getStr?.toOption)).getD ""
        unless id.isEmpty || specs.any (fun spec => spec.slug == id) do
          entries := entries.push snapshot
      let content := (Lean.Json.mkObj [("schemaVersion", Lean.toJson (1 : Nat)),
        ("demos", Lean.toJson entries)]).pretty
      IO.FS.writeFile (System.FilePath.mk output / "graph.json") content
      pure content
    else do
      let content ← IO.FS.readFile (System.FilePath.mk output / "graph.json")
      if !project then pure content else do
        let graph ← match Lean.Json.parse content with
          | .ok graph => pure graph
          | .error message => throw (IO.userError message)
        let graph := (graph.setObjVal! "scope" (Lean.toJson projectName)).setObjVal! "title" (Lean.toJson projectName)
        let graph := graph.setObjVal! "description" (Lean.toJson "Functions and types from the current Lean package. Dependencies and built-in demos are not included as source modules.")
        IO.FS.writeFile (System.FilePath.mk output / "graph.json") graph.pretty
        pure graph.pretty
    let json ← if gallery then pure json else do
      let graph ← match Lean.Json.parse json with
        | .ok value => pure value
        | .error error => throw (IO.userError error)
      let bundle ← match Lean.Json.parse bundledDemos with
        | .ok value => pure value
        | .error error => throw (IO.userError error)
      let entries ← match bundle.getObjVal? "demos" with
        | .ok value => pure value
        | .error error => throw (IO.userError error)
      pure ((graph.setObjVal! "demos" entries).pretty)
    let html := Cateye.Viewer.page json
    let htmlPath := System.FilePath.mk output / "index.html"
    IO.FS.writeFile htmlPath html
    if serve then
      let serverPath := System.FilePath.mk output / "server.py"
      IO.FS.writeFile serverPath server
      let child ← IO.Process.spawn {cmd := "python3", args := #["-u", serverPath.toString, htmlPath.toString]}
      return ← child.wait
    IO.println s!"Open {htmlPath} in your browser. No server or network required."
    return 0
  catch e =>
    IO.eprintln s!"cateye: {e}"
    return 1
