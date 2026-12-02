import PuddingCore.LeanFormat
open Pudding PuddingDB

partial def idents : Value → Array String
  | .ctor "Lean.ident" #[("name", .str n)] => #[n]
  | .ctor _ args => args.foldl (fun acc (_, v) => acc ++ idents v) #[]
  | .seq xs => xs.foldl (fun acc v => acc ++ idents v) #[]
  | _ => #[]

partial def rename (old new : String) : Value → Value
  | .ctor "Lean.ident" #[("name", .str n)] => .ctor "Lean.ident" #[("name", .str (if n == old then new else n))]
  | .ctor k args => .ctor k (args.map fun (a, v) => (a, rename old new v))
  | .seq xs => xs.map (rename old new) |> .seq
  | v => v

/-- Read Lean files with their imports: how many are read as trees, how long it takes, and whether a
renamed name is written back. -/
def main (args : List String) : IO Unit := do
  let args := if args.isEmpty then ["core/PuddingCore/Rank.lean", "core/PuddingCore/Wire.lean",
    "core/PuddingCore/Templates.lean", "pudding-db/PuddingDB/Lens.lean"] else args
  let mut trees := 0
  let mut raw := #[]
  let mut ms := 0
  let mut writes := 0
  for path in args do
    let source ← IO.FS.readFile path
    let t0 ← IO.monoMsNow
    let (v, l) ← LeanFormat.read "." path source
    ms := ms + (← IO.monoMsNow) - t0
    if l.isNone then
      raw := raw.push path
      LeanFormat.searchPath "."
      match ← LeanFormat.withCommands path source (fun _ => ()) with
      | .error e => IO.println s!"{path}: {e.take 300}"
      | .ok _ => IO.println s!"{path}: parsed but not exact"
      continue
    trees := trees + 1
    -- Rename the last name used in the file, and write it.
    if let some name := (idents v).back? then
      let renamed := rename name (name ++ "Renamed") v
      if let some _ ← LeanFormat.write "." path renamed l then writes := writes + 1
      else IO.println s!"{path}: renaming {name} was not written"
  IO.println s!"{args.length} files: {trees} read as trees, {raw.size} kept raw, {ms} ms reading; {writes} renames written"
  for p in raw do IO.println s!"  raw: {p}"
  unless raw.isEmpty && writes == trees do throw (IO.userError "every file should be read as a tree and renamed")
