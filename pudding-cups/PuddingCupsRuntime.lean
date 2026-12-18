import Lean

private def sources : List (String × String) := [
  ("cup_git.py", include_str "cup_git.py"),
  ("LIBHYDROGEN-LICENSE", include_str "crypto/vendor/LICENSE"),
  ("cup_events.py", include_str "cup_events.py"),
  ("history.py", include_str "history.py"),
  ("replication.py", include_str "replication.py"),
  ("clients.py", include_str "clients.py"),
  ("tui.py", include_str "tui.py"),
  ("lean-toolchain", include_str "../lean-toolchain"),
  ("desktop/Cargo.lock", include_str "desktop/Cargo.lock"),
  ("desktop/icon.hex", include_str "desktop/icon.hex"),
  ("desktop/Cargo.toml", include_str "desktop/Cargo.toml"),
  ("desktop/tauri.conf.json", include_str "desktop/tauri.conf.json"),
  ("desktop/build.rs", include_str "desktop/build.rs"),
  ("desktop/src/main.rs", include_str "desktop/src/main.rs"),
  ("pudding_cups.py", include_str "pudding_cups.py"), ("bounties.py", include_str "bounties.py"),
  ("groups.py", include_str "groups.py"), ("node_ui.py", include_str "node_ui.py"),
  ("ui/index.html", include_str "ui/index.html"), ("ui/app.js", include_str "ui/app.js"),
  ("ui/event-channel.js", include_str "ui/event-channel.js"),
  ("ui/style.css", include_str "ui/style.css"),
  ("ui/vendor/katex.min.js", include_str "ui/vendor/katex.min.js"),
  ("ui/vendor/markdown-it.min.js", include_str "ui/vendor/markdown-it.min.js"),
  ("ui/vendor/KATEX-LICENSE", include_str "ui/vendor/KATEX-LICENSE"),
  ("ui/vendor/MARKDOWN-IT-LICENSE", include_str "ui/vendor/MARKDOWN-IT-LICENSE")
]

def runPuddingCups (args : List String) : IO UInt32 := IO.FS.withTempDir fun dir => do
  IO.FS.createDirAll (dir / "desktop/src")
  IO.FS.createDirAll (dir / "ui/vendor")
  let exe ← IO.appPath
  for (name, contents) in sources do
    IO.FS.writeFile (dir / name) contents
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-I", "-c", "import sys; sys.pudding_cups_executable=sys.argv.pop(1); sys.path.insert(0,sys.argv.pop(1)); import pudding_cups; pudding_cups.entry()", exe.toString, dir.toString] ++ args.toArray
  }
  child.wait
