import PuddingDB.Repo

/-! Upgrading a log in an older format to the current one.

Formats 4, 5 and 6 store values, commits and the leaves of their trees in the same way. They differ only in
how trees are split: format 4 placed a pointer by the hash of its name, format 5 by its name with a node
for every digit, and format 6 skips the digits that all keys under a node share. So the leaves of a tree in
any of these formats can be found without knowing where its keys go: a node is a branch exactly when its
first edge is a branch atom, and no leaf has one.

The upgrade reads each version that way, from the oldest, and commits the same members and pointers into a
new log, with the same authors, messages and starting versions. Since a state's hash depends only on its
contents (`HoldsState.same_hash`), each new commit has the hash that the current program would have given
it. Then every version of the new log is read again with the proved readers and compared with the
original, before anything replaces the old file. -/

namespace PuddingDB.Upgrade
open Merkle Log Repo

/-- Each scope's members and pointers. -/
structure Snapshot where
  members : Std.HashMap String (Std.HashSet Value) := {}
  pointers : Std.HashMap String (Std.HashMap String Target) := {}

/-- The leaf edges of a tree in any format. A tree has at most `Tree.levels` branch levels. -/
def leaves (log : Log) (root : Option Stored) : IO (Array (Stored × Stored)) := do
  let some root := root | return #[]
  let mut out := #[]
  let mut todo := #[(root, Tree.levels + 1)]
  while h : todo.size > 0 do
    let (node, depth) := todo[todo.size - 1]
    todo := todo.pop
    if depth == 0 then throw (IO.userError "damaged database: a tree is too deep")
    let .at offset := node.link | throw (IO.userError "damaged database: expected a tree node")
    let edges ← log.store.node offset
    let some first := edges.head? | throw (IO.userError "damaged database: an empty tree node")
    if (← log.store.atom? first.1).any (·.kind == .branch) then
      for (edge, child) in edges do
        unless (← log.store.atom? edge).any (·.kind == .branch) do
          throw (IO.userError "damaged database: a branch with a leaf edge")
        todo := todo.push (← log.stored child, depth - 1)
    else
      for (edge, child) in edges do out := out.push (← log.stored edge, ← log.stored child)
  return out

/-- A version of a log in any of the formats that can be upgraded. -/
def read (log : Log) (commit : Commit) : IO Snapshot := do
  let store := log.store
  let mut snap : Snapshot := {}
  for scope in (← readScopes store commit.state).eraseDups do
    let mut members : Std.HashSet Value := {}
    for (edge, child) in ← leaves log (← root? store commit.state ⟨.members, scope⟩) do
      unless (← store.atom? edge.link) == some Tree.memberAtom do
        throw (IO.userError "damaged database: invalid member")
      let value ← getValue store child.link
      if members.contains value then throw (IO.userError "damaged database: a member is stored twice")
      members := members.insert value
    let mut pointers : Std.HashMap String Target := {}
    for (edge, child) in ← leaves log (← root? store commit.state ⟨.pointers, scope⟩) do
      let some ⟨.pointer, name⟩ ← store.atom? edge.link | throw (IO.userError "damaged database: invalid pointer")
      if pointers.contains name then throw (IO.userError "damaged database: a pointer is stored twice")
      pointers := pointers.insert name (← readTarget store child.link)
    unless members.isEmpty do snap := { snap with members := snap.members.insert scope members }
    unless pointers.isEmpty do snap := { snap with pointers := snap.pointers.insert scope pointers }
  return snap

/-- A version of a log in the current format, read with the proved readers. -/
def readCurrent (log : Log) (commit : Commit) : IO Snapshot := do
  let mut snap : Snapshot := {}
  for scope in ← scopes log commit do
    let members := Std.HashSet.ofArray (← members log commit scope)
    let pointers := Std.HashMap.ofList (← pointers log commit scope).toList
    unless members.isEmpty do snap := { snap with members := snap.members.insert scope members }
    unless pointers.isEmpty do snap := { snap with pointers := snap.pointers.insert scope pointers }
  return snap

def Snapshot.same (a b : Snapshot) : Bool :=
  a.members.size == b.members.size && a.pointers.size == b.pointers.size &&
    a.members.toList.all (fun (scope, vs) => (b.members.get? scope).any fun ws =>
      vs.size == ws.size && vs.toList.all ws.contains) &&
    a.pointers.toList.all fun (scope, ps) => (b.pointers.get? scope).any fun qs =>
      ps.size == qs.size && ps.toList.all fun (name, t) => qs.get? name == some t

/-- The changes and moves that turn one snapshot into the next, in order of scope and name. -/
def edits (before after : Snapshot) : Array Change × Array Move := Id.run do
  let scopes := (before.members.keys ++ after.members.keys).eraseDups.toArray.qsort (· < ·)
  let mut changes := #[]
  for scope in scopes do
    let old := before.members.getD scope {}
    let new := after.members.getD scope {}
    let add := (new.toArray.filter (!old.contains ·))
    let remove := (old.toArray.filter (!new.contains ·))
    unless add.isEmpty && remove.isEmpty do changes := changes.push ⟨scope, add, remove⟩
  let mut moves := #[]
  for scope in (before.pointers.keys ++ after.pointers.keys).eraseDups.toArray.qsort (· < ·) do
    let old := before.pointers.getD scope {}
    let new := after.pointers.getD scope {}
    for name in (old.keys ++ new.keys).eraseDups.toArray.qsort (· < ·) do
      let target := new.get? name
      unless old.get? name == target do moves := moves.push ⟨scope, name, target⟩
  return (changes, moves)

/-- The commits of a log, oldest first. -/
def chain (log : Log) : IO (Array Commit) := do
  let mut out := #[]
  let mut next ← head? log
  while true do
    let some c := next | break
    out := out.push c
    next ← c.previous.mapM (getCommit log)
  return out.reverse

private def offsetOf : Link → Option Nat
  | .at i => some i
  | .atom _ => none

/-- Write every version of `old` into a new log at `target`, then read the new log again and check that
each version is the same as the original. The original is checked first. Returns the number of commits. -/
def rewrite (old : Log) (target : System.FilePath) : IO Nat := do
  -- Every record's hash must be right, so that nothing damaged is carried into the new log.
  discard old.verify
  let commits ← chain old
  let log ← Log.open target (writable := true)
  let mut before : Snapshot := {}
  let mut made : Std.HashMap Nat Link := {}
  for c in commits do
    let now ← read old c
    let (changes, moves) := edits before now
    let base ← c.base.mapM fun link => do
      let some link := (offsetOf link).bind (made.get? ·)
        | throw (IO.userError "damaged database: a commit started from an unknown version")
      pure link
    let new ← commit log c.author c.message changes moves base
    let some offset := offsetOf c.link | throw (IO.userError "damaged database: invalid commit")
    made := made.insert offset new.link
    before := now
  -- Read the new file from disk, and compare every version and its details with the original.
  let reader ← Log.open target
  discard reader.verify
  let converted ← chain reader
  unless converted.size == commits.size do throw (IO.userError "the upgraded database has a different number of versions")
  for (c, n) in commits.zip converted do
    unless (← readCurrent reader n).same (← read old c) && n.author == c.author && n.message == c.message &&
        n.base == c.base.bind (offsetOf · |>.bind made.get?) do
      throw (IO.userError "an upgraded version does not match the original")
  return commits.size

end PuddingDB.Upgrade
