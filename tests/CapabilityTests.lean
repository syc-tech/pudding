import PuddingCore.Accounts

/-! Checks that changes to the site need permissions.

Building this file checks the types: a permission cannot be taken out of `Auth.reading`, and accounts
cannot be made up outside `PuddingCore.Accounts`. Running it checks the source: the few places that commit
without taking a permission themselves are the ones listed below, and only the command line acts as the
site's owner. -/

open Pudding.Auth

-- A permission cannot leave the reading it was made in, alone or with its accounts in a pair.
#check_failure (fun root => reading root fun _ c => pure (c.publish? "ada" "ada"))
#check_failure (fun root => reading root fun σ c => pure (⟨σ, c, c.publish? "ada" "ada"⟩ :
  (σ : Type) × (c : Current σ) × Option (Publish c "ada")))
-- Accounts cannot be made up, or read other than through their functions.
#check_failure (⟨{}⟩ : Current Unit)
#check_failure (Current.mk {} : Current Unit)
#check_failure (fun root => reading root fun _ c => pure c.state)
-- A permission needs the proof that the accounts allow it.
#check_failure (fun (c : Current Unit) => (⟨"ada", rfl⟩ : Publish c "ada"))

/-- Where the database is committed to directly, and how often. Each of these takes a permission or an
`Owner`, or commits what earlier permissions allowed:
- `Room.move` is reached only through `moveAddress`, which takes a `Publish`, and from `share`, which takes
  a `Write` and lets someone who edited a notebook take down what it published. `Room.save` commits the
  edits that `submit` accepted, each with a `Write`.
- `Files.sync` takes an `Owner`, and `Workspace.publish` a `Writer`.
- The socket service commits with a `CommitTo` for every scope it changes, directly or through
  `Translate.put`. -/
def direct : List (String × String × Nat) := [
  ("core/PuddingCore/Room.lean", " publish root", 1),
  ("core/PuddingCore/Room.lean", " publish room.root", 1),
  ("core/PuddingCore/Files.lean", " publish root", 1),
  ("core/PuddingCore.lean", "History.publish ", 1),
  ("pudding-db/PuddingDB/Service.lean", " publish root", 1),
  ("pudding-db/PuddingDB/Service.lean", "Translate.put ", 1),
  ("pudding-db/PuddingDB/Translate.lean", " publish root", 1),
  ("core/PuddingCore/Accounts.lean", "Owner.commandLine", 1),
  ("core/PuddingCore/CLI.lean", "Owner.commandLine", 2)]

def count (text pattern : String) : Nat := (text.splitOn pattern).length - 1

def main : IO Unit := do
  let mut files := #[]
  for dir in ["core", "pudding-db/PuddingDB"] do
    files := files ++ (← System.FilePath.walkDir dir).filter fun p =>
      p.extension == some "lean" && p.fileName != some "EditorAssets.lean"
  let mut problems := #[]
  for file in files do
    let text ← IO.FS.readFile file
    -- A commit through a function that takes a permission is spelled `w.publish` or `UI.publish`, which
    -- these do not match.
    for pattern in [" publish root", " publish room.root", "History.publish ", "Translate.put ", "Owner.commandLine"] do
      let expected := ((direct.find? fun (f, p, _) => f == file.toString && p == pattern).map (·.2.2)).getD 0
      let found := count text pattern
      unless found == expected do
        problems := problems.push s!"{file}: `{pattern.trimAscii}` {found} time(s), expected {expected}"
  for (file, _, _) in direct do
    unless files.any (·.toString == file) do problems := problems.push s!"{file} is missing"
  unless problems.isEmpty do
    throw (IO.userError ("Commits that may not need a permission:\n" ++ "\n".intercalate problems.toList))
  IO.println s!"capability tests passed: {files.size} files, and permissions stay inside their reading"
