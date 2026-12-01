import PuddingDB.File
open PuddingDB

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def fails (act : IO α) : IO Bool := do
  try
    discard act
    pure false
  catch _ => pure true

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "data"
  check (← fails (File.open path)) "opening a missing file for reading must fail"
  let file ← File.open path (writable := true)
  check ((← file.size) == 0 && (← file.read 0 10).isEmpty) "a new file is empty"
  file.write 0 "hello world".toUTF8
  file.write 6 "there".toUTF8
  check ((← file.read 0 100) == "hello there".toUTF8) "short read at the end of the file"
  check ((← file.read 6 3) == "the".toUTF8) "read at a position"
  check ((← file.read 11 5).isEmpty && (← file.read 1000 5).isEmpty) "reads at and past the end are empty"
  check ((← file.read 0 0).isEmpty) "empty read"
  file.write 20 "x".toUTF8
  check ((← file.size) == 21 && (← file.read 11 9) == ByteArray.mk (Array.replicate 9 0)) "gaps are zeros"
  file.truncate 5
  check ((← file.size) == 5 && (← file.read 0 100) == "hello".toUTF8) "truncate"
  file.sync
  file.barrier
  let large := ByteArray.mk ((Array.range 3000000).map (·.toUInt8))
  file.write 5 large
  check ((← file.read 5 3000000) == large) "large write and read"
  let reader ← File.open path
  check ((← reader.read 0 5) == "hello".toUTF8) "a second handle reads the same file"
  check (← fails (reader.write 0 "no".toUTF8)) "a read-only handle must not write"
  check (← fails (reader.truncate 0)) "a read-only handle must not truncate"
  -- These offsets do not fit in C's signed file offset.
  check (← fails (file.read 0xFFFFFFFFFFFFFFFF 1)) "reject a read offset that is too large"
  check (← fails (file.write 0x7FFFFFFFFFFFFFFF "x".toUTF8)) "reject a write that ends past the limit"
  check (← fails (file.truncate 0x8000000000000000)) "reject a size that is too large"
  check (← fails (file.read 0 0xFFFFFFFFFFFFFFFF)) "reject a read size that is too large"
  check ((← file.size) == 3000005) "failed calls must not change the file"
  (← File.open dir).sync
  -- Handles must close when they are no longer used, or this would run out of them.
  for _ in [0:20000] do discard (File.open path)
  let tasks ← (List.range 8).mapM fun i => IO.asTask do
    for j in [0:500] do
      let offset := (4000000 + i * 1000 + j).toUInt64
      file.write offset (ByteArray.mk #[i.toUInt8])
      check ((← file.read offset 1) == ByteArray.mk #[i.toUInt8]) "parallel positioned access"
  for task in tasks do IO.ofExcept task.get
  IO.println "All file checks passed."
