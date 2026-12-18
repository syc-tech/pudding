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

/-- Base64, so binary files such as fonts can be written into a Lean string. -/
def base64 (bytes : ByteArray) : String := Id.run do
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let mut out := ""
  let mut i := 0
  while i < bytes.size do
    let b0 := bytes[i]!.toNat
    let b1 := if i + 1 < bytes.size then bytes[i + 1]!.toNat else 0
    let b2 := if i + 2 < bytes.size then bytes[i + 2]!.toNat else 0
    let n := b0 * 65536 + b1 * 256 + b2
    out := out.push table[n / 262144 % 64]! |>.push table[n / 4096 % 64]!
    out := out.push (if i + 1 < bytes.size then table[n / 64 % 64]! else '=')
    out := out.push (if i + 2 < bytes.size then table[n % 64]! else '=')
    i := i + 3
  return out

/-- The editor's files, written into `PuddingCore/EditorAssets.lean`: text files as strings, and fonts as
base64. The server serves them from there, so it needs no network, and because that module's text changes
whenever a file does, Lake rebuilds it. -/
target editorAssets pkg : FilePath := do
  let dir : FilePath := pkg.dir / "core" / "editor"
  let names : Array String := #["editor.js", "text.js", "page.js", "page.css", "charts.js", "editor.css", "account.css", "editor.html",
    "vendor/protobuf.min.js", "vendor/katex.min.js", "vendor/katex.min.css", "vendor/penrose.js"]
  let fonts ← (dir / "vendor" / "fonts").readDir
  let fontNames : Array String := (fonts.filter (·.fileName.endsWith ".woff2")).map (·.fileName) |>.qsort (· < ·)
  let paths : Array FilePath := names.map fun (n : String) => dir.join (System.FilePath.mk n)
  let fontPaths : Array FilePath := fontNames.map fun (n : String) => dir / "vendor" / "fonts" / n
  let inputs ← paths.mapM fun p => inputTextFile p
  let fontInputs ← fontPaths.mapM fun p => inputBinFile p
  let proto ← inputTextFile (pkg.dir / "core" / "protocol" / "editor.proto")
  let out := pkg.dir / "core" / "PuddingCore" / "EditorAssets.lean"
  (Job.collectArray (inputs.push proto ++ fontInputs)).mapM fun _ => do
    let mut text := "/-! Written by the lakefile from `core/editor` and `core/protocol/editor.proto`. Do not edit. -/\n\n" ++
      "namespace Pudding.EditorAssets\n\ndef files : List (String × String) := [\n"
    for (n, p) in names.zip paths do
      text := text ++ s!"  ({((n.splitOn "/").getLast!).quote}, {(← IO.FS.readFile p).quote}),\n"
    text := text ++ s!"  (\"editor.proto\", {(← IO.FS.readFile (pkg.dir / "core" / "protocol" / "editor.proto")).quote})]\n\n"
    text := text ++ "/-- Fonts, as base64. -/\ndef fonts : List (String × String) := [\n"
    for (n, p) in fontNames.zip fontPaths do
      text := text ++ s!"  ({n.quote}, {(base64 (← IO.FS.readBinFile p)).quote}),\n"
    text := text ++ "]\n\nend Pudding.EditorAssets\n"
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

lean_exe capabilityTests where
  root := `CapabilityTests
  srcDir := "tests"

lean_exe pudding where
  root := `PuddingMain
  srcDir := "core"
  -- Building only the program must still write the editor's current files into it.
  extraDepTargets := #[`editorAssets]

lean_exe «pudding-db» where
  root := `DatabaseMain
  srcDir := "pudding-db"

lean_exe formatFixture where
  root := `MakeFormatFixture
  srcDir := "tests"

/-- Code that tests share. -/
lean_lib TestSupport where
  srcDir := "tests"
  roots := #[`FormatHistory]

lean_exe upgradeTests where
  root := `UpgradeTests
  srcDir := "tests"

/-! ## Pudding Cups

The peer-to-peer workspace in `pudding-cups/`. Its runtime is Python that the Lean launcher carries inside
the executable, plus one C file for encrypted replication. -/

/-- Encryption for Pudding Cups replicas, over the vendored libhydrogen. -/
target cupsCrypto pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "pudding-cups" / "crypto" / "box.c")
  let vendor ← inputTextFile (pkg.dir / "pudding-cups" / "crypto" / "vendor" / "hydrogen.c")
  let inputs ← (Job.collectArray #[src, vendor]).mapM fun files => pure files[0]!
  let cc ← if System.Platform.isWindows then getLeanCc else pure ("cc" : FilePath)
  buildO (pkg.buildDir / "pudding-cups" / "crypto" / "box.o") inputs #[] #["-O2"] cc

/-- The files `PuddingCupsRuntime` reads with `include_str`, relative to `pudding-cups/`. Lake does not see
`include_str`, so the runtime depends on this target to be rebuilt when one of them changes. -/
def cupsEmbedded : Array FilePath := #[
  "pudding_cups.py", "cup_events.py", "cup_git.py", "history.py", "replication.py", "groups.py",
  "bounties.py", "node_ui.py", "clients.py", "tui.py",
  "ui/index.html", "ui/app.js", "ui/event-channel.js", "ui/style.css",
  "ui/vendor/katex.min.js", "ui/vendor/markdown-it.min.js", "ui/vendor/KATEX-LICENSE",
  "ui/vendor/MARKDOWN-IT-LICENSE", "crypto/vendor/LICENSE",
  "desktop/Cargo.lock", "desktop/Cargo.toml", "desktop/tauri.conf.json", "desktop/build.rs",
  "desktop/src/main.rs", "desktop/icon.hex"]

target cupsSources pkg : Unit := do
  let files ← cupsEmbedded.mapM fun name => inputTextFile (pkg.dir / "pudding-cups" / name)
  let toolchain ← inputTextFile (pkg.dir / "lean-toolchain")
  (Job.collectArray (files.push toolchain)).mapM fun _ => pure ()

lean_lib PuddingCupsRuntime where
  srcDir := "pudding-cups"
  moreLinkObjs := #[cupsCrypto]
  needs := #[`@/cupsSources]

lean_lib CupTask where
  srcDir := "pudding-cups"

/-- What the Pudding Cups programs share. -/
lean_lib CupsProgram where
  srcDir := "pudding-cups"
  needs := #[`@/cupsSources]

lean_exe «pudding-cups» where
  root := `CupsMain
  srcDir := "pudding-cups"
  needs := #[`@/cupsSources]
  moreLinkArgs := if System.Platform.isWindows then #["-ladvapi32"] else #[]

/-- Git's helper for `cup://` remotes: a checkout of one cup. -/
lean_exe «git-remote-cup» where
  root := `GitRemoteCup
  srcDir := "pudding-cups"
  needs := #[`@/cupsSources]
  moreLinkArgs := if System.Platform.isWindows then #["-ladvapi32"] else #[]

/-- Git's helper for `cups://` remotes: a published package. -/
lean_exe «git-remote-cups» where
  root := `GitRemoteCups
  srcDir := "pudding-cups"
  needs := #[`@/cupsSources]
  moreLinkArgs := if System.Platform.isWindows then #["-ladvapi32"] else #[]

/-! ## Cateye

The diagram viewer in `cateye/`: types as objects, functions as arrows. -/

/-- The viewer's files, which `CateyeMain` reads with `include_str`. -/
target cateyeAssets pkg : Unit := do
  let names : Array FilePath := #["web/demos.json", "web/index.html", "web/server.py", "web/layout.js",
    "web/scaffold.js", "web/vendor/tex-svg-3.2.2.js", "web/vendor/LICENSE.MathJax"]
  let files ← names.mapM fun name => inputTextFile (pkg.dir / "cateye" / name)
  (Job.collectArray files).mapM fun _ => pure ()

lean_lib Cateye where
  srcDir := "cateye"
  needs := #[`@/cateyeAssets]

/-- Cateye's examples. -/
lean_lib CateyeDemos where
  srcDir := "cateye"
  roots := #[`Demos]

lean_exe cateye where
  root := `CateyeMain
  srcDir := "cateye"
  supportInterpreter := true
  needs := #[`@/cateyeAssets]

lean_exe «pudding-blog» where
  root := `BlogMain
  srcDir := "static-blog"

lean_exe blogTests where
  root := `BlogTests
  srcDir := "tests"
