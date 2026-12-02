import Lake
open System Lake DSL

package pudding where
  version := v!"0.1.0"
  testDriver := "dbTests"

require MD4Lean from git
  "https://github.com/acmepjz/md4lean.git" @ "1651a1ae9f51979811c934203503a2c383c79d3e"

require L4YAML from git
  "https://github.com/nasa-jpl/L4YAML.git" @ "d5cf364dd623863b4c4ccae06bb6753e2c12df72"

require jose from git
  "https://github.com/paulbutcher/lean-jose" @ "f7ae945bca936381a0385b52278f98774a8715f0"

require «lean-libcrypto» from git
  "https://github.com/paulbutcher/lean-libcrypto" @ "150cad7ae2e0f9ea0241b4320b0fb6ad5e76716b"

require protobuf from git
  "https://github.com/Lean-zh/protobuf" @ "406da521c0ebb47207be28e3d9ef738de95a4dd3"

/-- The database's only C code: a file handle that can read and write at any position. -/
target file.o pkg : FilePath := do
  let source ← inputTextFile <| pkg.dir / "pudding-db" / "native" / "file.c"
  let flags := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "native" / "file.o") source flags
    (traceArgs := #["-fPIC", "-O2", "-Wall", "-Wextra", "-Werror"]) (extraDepTrace := getLeanTrace)

extern_lib puddingfile pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "puddingfile") #[← file.o.fetch]

@[default_target]
lean_lib PuddingDB where
  srcDir := "pudding-db"

/-- The editor's files, written into `PuddingCore/EditorAssets.lean` as strings. The server serves them
from there, and because that module's text changes whenever a file does, Lake rebuilds it. -/
target editorAssets pkg : FilePath := do
  let names : Array String := #["editor.js", "text.js", "editor.css", "editor.html", "vendor/protobuf.min.js"]
  let dir : FilePath := pkg.dir / "core" / "editor"
  let paths : Array FilePath := names.map fun (n : String) => dir.join (System.FilePath.mk n)
  let inputs ← paths.mapM fun p => inputTextFile p
  let proto ← inputTextFile (pkg.dir / "core" / "protocol" / "editor.proto")
  let out := pkg.dir / "core" / "PuddingCore" / "EditorAssets.lean"
  (Job.collectArray (inputs.push proto)).mapM fun _ => do
    let mut text := "/-! Written by the lakefile from `core/editor` and `core/protocol/editor.proto`. Do not edit. -/\n\n" ++
      "namespace Pudding.EditorAssets\n\ndef files : List (String × String) := [\n"
    for (n, p) in names.zip paths do
      text := text ++ s!"  ({n.quote}, {(← IO.FS.readFile p).quote}),\n"
    text := text ++ s!"  (\"editor.proto\", {(← IO.FS.readFile (pkg.dir / "core" / "protocol" / "editor.proto")).quote})]\n\nend Pudding.EditorAssets\n"
    let old ← if ← out.pathExists then IO.FS.readFile out else pure ""
    unless old == text do IO.FS.writeFile out text
    return out

@[default_target]
lean_lib PuddingCore where
  srcDir := "core"
  extraDepTargets := #[`editorAssets]

lean_exe dbTests where
  root := `DBTests
  srcDir := "tests"

lean_exe fileTests where
  root := `FileTests
  srcDir := "tests"

lean_exe storeTests where
  root := `StoreTests
  srcDir := "tests"

lean_exe outlineTests where
  root := `OutlineTests
  srcDir := "tests"

lean_exe wireTests where
  root := `WireTests
  srcDir := "tests"

lean_exe formatTests where
  root := `FormatTests
  srcDir := "tests"

lean_exe filesTests where
  root := `FilesTests
  srcDir := "tests"

lean_exe yamlTests where
  root := `YamlTests
  srcDir := "tests"

lean_exe leanTests where
  root := `LeanTests
  srcDir := "tests"

lean_exe «pudding-lean» where
  root := `LeanMain
  srcDir := "core"
  supportInterpreter := true

lean_exe latexTests where
  root := `LatexTests
  srcDir := "tests"

lean_exe roomTests where
  root := `RoomTests
  srcDir := "tests"

lean_exe pudding where
  root := `PuddingMain
  srcDir := "core"

lean_exe «pudding-db» where
  root := `DatabaseMain
  srcDir := "pudding-db"
