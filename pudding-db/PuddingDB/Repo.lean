import PuddingDB.Log
import PuddingDB.StateProofs

/-! Versions stored in a log. This only connects the proved code in `State` to the file. The log's tip is
the only record that is overwritten. -/

namespace PuddingDB.Repo
open Merkle Log

def getCommit (log : Log) (link : Link) : IO Commit := readCommit log.store link

def head? (log : Log) : IO (Option Commit) := do
  let tip ← log.tip
  if tip.commit == 0 then return none
  let commit ← getCommit log (.at tip.commit)
  unless commit.hash == tip.hash do
    throw (IO.userError "damaged database: the current commit has the wrong hash")
  return some commit

/-- The scopes that have members or pointers, in name order. -/
def scopes (log : Log) (commit : Commit) : IO (Array String) := do
  return (Std.HashSet.ofList (← readScopes log.store commit.state)).toArray.qsort (· < ·)

/-- The members of a scope, in no particular order. -/
def members (log : Log) (commit : Commit) (scope : String) : IO (Array Value) := do
  return (← readMembers log.store commit.state scope).toArray

def contains (log : Log) (commit : Commit) (scope : String) (value : Hash) : IO Bool :=
  hasMember log.store commit.state scope value

def pointer? (log : Log) (commit : Commit) (scope name : String) : IO (Option Target) :=
  readPointer log.store commit.state scope name

/-- Every pointer in a scope, in name order. -/
def pointers (log : Log) (commit : Commit) (scope : String) : IO (Array (String × Target)) := do
  return (← readPointers log.store commit.state scope).toArray.qsort fun a b => a.1 < b.1

/-- The pointers of a scope whose names start with a prefix, in name order. Only the part of the tree that
holds them is read. A prefix that no valid name can start with gives none. -/
def pointersUnder (log : Log) (commit : Commit) (scope pre : String) : IO (Array (String × Target)) := do
  unless Tree.validName pre do return #[]
  return (← readPointersUnder log.store commit.state scope pre).toArray.qsort fun a b => a.1 < b.1

/-- The stored objects that make up a scope: its members and pointer targets, but not layouts. -/
def scopeObjects (log : Log) (commit : Commit) (scope : String) : IO (Array Stored) := do
  return (← readObjects log.store commit.state scope).toArray

/-- The hash of the object a pointer refers to, without its layout. -/
def targetHash? (log : Log) (commit : Commit) (scope name : String) : IO (Option Hash) := do
  let some entry ← findPointer log.store commit.state scope name | return none
  return some (← targetObject log.store entry.child.link).hash

/-- Apply every change and pointer move together, or none of them. -/
def commit (log : Log) (author message : String) (changes : Array Change := #[]) (moves : Array Move := #[])
    (base : Option Link := none) : IO Commit := do
  let stored ← try makeCommit log.store (← head? log) author message changes.toList moves.toList base catch e =>
    log.rollback
    throw e
  log.publish stored
  getCommit log stored.link

end PuddingDB.Repo
