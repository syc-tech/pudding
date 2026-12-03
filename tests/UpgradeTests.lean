import FormatHistory
import PuddingDB.History
open PuddingDB PuddingDB.History PuddingDB.Repo

/-! Databases written by the program of each older format upgrade to exactly what the current program
writes for the same history, and a database in the current format keeps opening. The fixtures were written
by `formatFixture`, built from the last commit that used each format. -/

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def fails (action : IO α) : IO (Option String) := do
  try discard action; return none
  catch e => return some (toString e)

/-- The commit hashes of a database, oldest first. -/
private def hashes (root : System.FilePath) : IO (Array Merkle.Hash) := do
  let v ← Version.current root
  let some log := v.log | return #[]
  return (← Upgrade.chain log).map (·.hash)

private def install (fixture root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (root / ".pudding")
  IO.FS.writeBinFile (currentPath root) (← IO.FS.readBinFile fixture)

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let fixtures : System.FilePath := "tests/fixtures/formats"
  let expected ← (FormatHistory.write (dir / "expected.pudding")).map (·.map (·.hash))
  check (expected.size == FormatHistory.steps.length) "the history is written"
  for format in [4, 5] do
    let root := dir / s!"site{format}"
    let fixture := fixtures / s!"format{format}.pudding"
    install fixture root
    let refused ← fails (Version.current root)
    check (refused.any (·.contains "Run `pudding migrate`")) s!"format {format} is refused with advice: {refused}"
    check ((← upgrade root) == some (format, expected.size)) s!"format {format} upgrades every commit"
    check ((← hashes root) == expected) s!"format {format} upgrades to exactly the current commits"
    check ((← IO.FS.readBinFile (currentPath root |>.addExtension s!"format{format}")) == (← IO.FS.readBinFile fixture))
      s!"the format {format} original is kept"
    check (!(← (currentPath root |>.addExtension "upgrading").pathExists)) "no temporary file is left"
    check ((← upgrade root).isNone) "a second upgrade does nothing"
    let head ← Version.current root
    let next ← publish root "test" { base := head.id, message := "After", changes := #[⟨"main", #[.int 99], #[]⟩] }
    check (next matches .ok _) s!"format {format} takes new commits after upgrading"
    check (((← (← Version.current root).state).roots "main").contains (.int 99)) "and reads them"
  -- The current format keeps opening, with the same commits.
  let root := dir / "site6"
  install (fixtures / "format6.pudding") root
  check ((← upgrade root).isNone) "the current format needs no upgrade"
  check ((← hashes root) == expected) "the current format reads as it was written"
  -- A damaged original is refused, and nothing is replaced.
  let root := dir / "damaged"
  let bytes ← IO.FS.readBinFile (fixtures / "format4.pudding")
  let damaged := bytes.set! (bytes.size - 200) (bytes.get! (bytes.size - 200) ^^^ 0xff)
  IO.FS.createDirAll (root / ".pudding")
  IO.FS.writeBinFile (currentPath root) damaged
  check ((← fails (upgrade root)).isSome) "a damaged database does not upgrade"
  check ((← IO.FS.readBinFile (currentPath root)) == damaged) "and is left as it was"
  check (!(← (currentPath root |>.addExtension "upgrading").pathExists)) "with no temporary file"
  check (!(← (currentPath root |>.addExtension "format4").pathExists)) "and no copy"
  IO.println s!"Formats 4 and 5 upgrade to exactly the current {expected.size} commits, and format 6 still opens."
