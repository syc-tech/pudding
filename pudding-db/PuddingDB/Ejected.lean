import PuddingDB

namespace PuddingDB

/-- An object whose authoritative representation lives in a separate file.
The printer receives the old file so it can preserve layout and unrelated fields. -/
structure Ejected (α : Type) where
  path : System.FilePath
  parse : String → Except String α
  print : String → α → Except String String

namespace Ejected

def read (entry : Ejected α) : IO α := do
  let source ← IO.FS.readFile entry.path
  IO.ofExcept ((entry.parse source).mapError fun e => s!"{entry.path}: {e}")

/-- Materialize just for this query. Start from the original store each time so
a changed or deleted external object cannot leave an old root behind. -/
def snapshot [Encode α] [Decode α] (entries : Array (Ejected α)) (base := Store.empty)
    (scope := "main") (pattern : HasSchema α := by pudding_schema) : IO Store := do
  let mut db := base
  for entry in entries do
    db ← IO.ofExcept (db.insert (← entry.read) scope pattern)
  return db

/-- Single-file write-through. Verify the encoding before replacing the source.
This is a local editing operation, not a transaction across files. -/
def update [Encode α] [Decode α] (entry : Ejected α) (change : α → Except String α)
    (pattern : HasSchema α := by pudding_schema) : IO Unit := do
  let path := entry.path
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError s!"not a file: {path}")
  let old ← IO.FS.readFile path
  let next ← IO.ofExcept (entry.parse old >>= change)
  let value ← IO.ofExcept (toValue next pattern)
  let text ← IO.ofExcept (entry.print old next)
  let check ← IO.ofExcept (entry.parse text)
  unless (← IO.ofExcept (toValue check pattern)) == value do
    throw (IO.userError s!"cannot round-trip {path}")
  if text == old then return
  let tmp := path.addExtension "writing"
  let handle ← IO.FS.Handle.mk tmp .writeNew
  try
    handle.putStr text
    handle.flush
    unless (← IO.FS.readFile path) == old do throw (IO.userError s!"changed during edit: {path}")
    IO.FS.rename tmp path
  catch error =>
    IO.FS.removeFile tmp
    throw error

end Ejected
end PuddingDB
