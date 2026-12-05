import PuddingDB
import PuddingDB.Repo
import PuddingDB.Merge
import PuddingDB.View
import PuddingDB.Legacy
import PuddingDB.Upgrade
import Leancrypto.Codec.Hex

/-! Checked transactions on top of the versioned store in `Repo`. -/

namespace PuddingDB.History
open Lean Repo Log

abbrev Change := Repo.Change

structure Transaction where
  base : String
  message : String
  changes : Array Change
  strict : Option Bool := none
  moves : Option (Array Move) := none
  deriving ToJson, FromJson

/-- Scopes are sets, so this ignores the order of their members. -/
def diff (old next : Store) : Array Change := Id.run do
  let mut changes := #[]
  let scopes := next.scopes ++ old.scopes.filter (!next.scopes.contains ·)
  for scope in scopes.qsort (· < ·) do
    let add := (next.roots scope).filter (!old.contains scope ·)
    let remove := (old.roots scope).filter (!next.contains scope ·)
    unless add.isEmpty && remove.isEmpty do changes := changes.push ⟨scope, add, remove⟩
  return changes

def applyChanges (data : Store) (changes : Array Change) : Except String Store := do
  let mut data := data
  for c in changes do
    for v in c.remove do data := data.eraseValue c.scope v
    for v in c.add do data ← data.insertValue c.scope v
  return data

def currentPath (root : System.FilePath) := root / ".pudding" / "store.pudding"

/-- The ID of the empty version that comes before every first commit. -/
def emptyId := String.ofList (List.replicate 64 '0')

def hexId (h : Merkle.Hash) : String := Leancrypto.Codec.Hex.encodeString (Merkle.putHash .empty h)

/-- One version of the database. The empty version has no commit. -/
structure Version where
  log : Option Log
  commit : Option Commit

/-- The empty version of a new database has no log, so there is nothing to read. -/
def Version.store (v : Version) : Log.Store IO :=
  match v.log with
  | some log => log.store
  | none =>
    let fail := fun {α : Type} (message : String) => (throw (IO.userError message) : IO α)
    let missing := fun {α : Type} => fail (α := α) "there is no database"
    { fail, atom? := fun _ => missing, node := fun _ => missing, hash := fun _ => missing,
      atomHash := fun _ => missing,
      putAtom := fun _ => missing, putNode := fun _ _ => missing }

def Version.id (v : Version) : String := (v.commit.map fun c => hexId c.hash).getD emptyId

/-- The members of every scope, or only those of the scopes the caller may see. -/
def Version.state (v : Version) (visible : String → Bool := fun _ => true) : IO Store := do
  let some log := v.log | return .empty
  let some commit := v.commit | return .empty
  let mut state := Store.empty
  for scope in (← scopes log commit).filter visible do
    for value in ← members log commit scope do state ← IO.ofExcept (state.insertValue scope value)
  return state

/-- The scopes that have members or pointers in this version. -/
def Version.scopes (v : Version) : IO (Array String) := do
  match v.log, v.commit with
  | some log, some commit => return (← Repo.scopes log commit).toList.eraseDups.toArray
  | _, _ => return #[]

/-- What a caller may query in this version. -/
def Version.view (v : Version) (visible : String → Bool) : IO View := do
  match v.log, v.commit with
  | some log, some commit => View.load log commit visible
  | _, _ => return {}

def Version.pointer? (v : Version) (scope name : String) : IO (Option Target) := do
  match v.log, v.commit with
  | some log, some commit => Repo.pointer? log commit scope name
  | _, _ => return none

/-- A pointer, as it is sent between processes. -/
structure Named where
  name : String
  target : Target
  deriving ToJson, FromJson

/-- The pointers of a scope whose names start with a prefix, in name order. -/
def Version.pointersUnder (v : Version) (scope pre : String) : IO (Array (String × Target)) := do
  match v.log, v.commit with
  | some log, some commit => Repo.pointersUnder log commit scope pre
  | _, _ => return #[]

private def idOf (log : Log) (link : Option Link) : IO String := do
  match link with
  | some link => return hexId (← log.hash link)
  | none => return emptyId

/-- The IDs of the previous commit and of the commit that the author started from. -/
def Version.parents (v : Version) : IO (Option (String × String)) := do
  match v.log, v.commit with
  | some log, some c => return some (← idOf log c.previous, ← idOf log c.base)
  | _, _ => return none

/-- Never treat an older database as an empty one. -/
private def rejectOlder (root : System.FilePath) : IO Unit := do
  for name in ["current.pudding", "history.pudding", "site.pudding"] do
    let path := root / ".pudding" / name
    if ← path.pathExists then
      throw (IO.userError <| s!"{path} uses an older format. " ++
        if name == "history.pudding" then "This version cannot read it. Move it aside, then run `pudding import`."
        else "Run `pudding migrate` to convert it. If that is not possible, move it aside and run `pudding import`.")

def Version.current (root : System.FilePath) : IO Version := do
  let path := currentPath root
  unless ← path.pathExists do
    rejectOlder root
    return ⟨none, none⟩
  let log ← Log.open path
  return ⟨some log, ← head? log⟩

/-- Find an earlier version. Only the links between commits are followed, and its state is read directly. -/
def Version.find? (v : Version) (id : String) : IO (Option Version) := do
  if id == emptyId then return some { v with commit := none }
  let some log := v.log | return none
  let mut next := v.commit
  repeat
    let some commit := next | return none
    if hexId commit.hash == id then return some { v with commit := some commit }
    next ← commit.previous.mapM (getCommit log)
  return none

inductive Rejection where
  | unknownBase
  | invalid (message : String)
  | conflict (head : String) (scopes : Array String)
  deriving ToJson, FromJson, Repr

private def withLock (root : System.FilePath) (action : IO α) : IO α := do
  let dir := root / ".pudding"
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / "history.lock") .append
  lock.lock
  try action finally lock.unlock

/-- All publishers, embedded or remote, read the current version again under the same OS lock. -/
def publish (root : System.FilePath) (author : String) (tx : Transaction) : IO (Except Rejection String) :=
  withLock root do
    let head ← Version.current root
    let some base ← head.find? tx.base | return .error .unknownBase
    if tx.strict == some true && base.id != head.id then return .error (.conflict head.id #[])
    match ← plan head.store base.commit head.commit tx.changes.toList (tx.moves.getD #[]).toList with
    | .error (.invalid message) => return .error (.invalid message)
    | .error (.conflict scopes) => return .error (.conflict head.id scopes.toArray)
    | .ok (changes, moves) =>
      if changes.isEmpty && moves.isEmpty then return .ok head.id
      -- The lock is still held, so this opens the version that the plan was made for.
      let log ← Log.open (currentPath root) (writable := true)
      let commit ← Repo.commit log author tx.message changes.toArray moves.toArray (base.commit.map (·.link))
      return .ok (hexId commit.hash)

/-- Upgrade the database from an older format of the log, if it is in one. Every version is compared with
the original before the new file takes its place, and the original is kept beside it as
`store.pudding.formatN`. Commit IDs stay the same, since they depend only on what each version holds.
Returns the older format and the number of commits. -/
def upgrade (root : System.FilePath) : IO (Option (Nat × Nat)) := withLock root do
  let path := currentPath root
  unless ← path.pathExists do return none
  let old ← Log.open path (older := true)
  if old.format == Log.currentFormat then return none
  let kept := path.addExtension s!"format{old.format}"
  if ← kept.pathExists then throw (IO.userError s!"{kept} already exists. Move it aside, then upgrade again.")
  let temporary := path.addExtension "upgrading"
  for stale in [temporary, temporary.addExtension "index"] do
    if ← stale.pathExists then IO.FS.removeFile stale
  let count ← try Upgrade.rewrite old temporary catch e =>
    for written in [temporary, temporary.addExtension "index"] do
      if ← written.pathExists then IO.FS.removeFile written
    throw e
  -- Keep a copy of the original first, so that replacing it is a single step that leaves one or the other.
  IO.FS.writeBinFile kept (← IO.FS.readBinFile path)
  (← File.open kept (writable := true)).sync
  IO.FS.rename temporary path
  let index := temporary.addExtension "index"
  if ← index.pathExists then IO.FS.rename index (path.addExtension "index")
  if let some parent := path.parent then (← File.open parent).sync
  return some (old.format, count)

/-- Convert a version 3 database. Every version is compared with the original before the new file is put
in place. The old files are not changed. Commit IDs do change. Returns the number of commits. -/
def migrate (root : System.FilePath) : IO Nat := withLock root do
  let target := currentPath root
  if ← target.pathExists then throw (IO.userError s!"{target} already exists")
  let site := root / ".pudding" / "site.pudding"
  let old ← if ← (Legacy.currentPath root).pathExists then
      (← Legacy.versions root).mapM fun (r, state) => return (some (Legacy.revisionId r, r.parent, r.base), r.author, r.message, state)
    else if ← site.pathExists then pure #[(none, "", "Initial snapshot", ← Store.load site)]
    else throw (IO.userError "there is no older database to convert")
  let temporary := target.addExtension "migrating"
  for path in [temporary, temporary.addExtension "index"] do
    if ← path.pathExists then IO.FS.removeFile path
  let log ← Log.open temporary (writable := true)
  let mut state := Store.empty
  let mut links : Std.HashMap String Link := {}
  let mut commits := #[]
  for (ids, author, message, next) in old do
    let base ← match ids with
      | some (_, _, some base) =>
        let some link := links[base]? | throw (IO.userError "an old commit has an unknown base")
        pure (some link)
      | _ => pure none
    let commit ← Repo.commit log author message (diff state next) #[] base
    if let some (id, _) := ids then links := links.insert id commit.link
    commits := commits.push commit
    state := next
  -- Read the new file from disk, and compare every version and its details with the original.
  let reader ← Log.open temporary
  discard reader.verify
  let mut next ← head? reader
  for (ids, author, message, expected) in old.reverse do
    let some commit := next | throw (IO.userError "the converted database is missing a version")
    let converted ← Version.state ⟨some reader, some commit⟩
    unless (diff expected converted).isEmpty && commit.author == author && commit.message == message &&
        commit.base == (ids.bind (·.2.2)).bind (links[·]?) do
      throw (IO.userError "a converted version does not match the original")
    next ← commit.previous.mapM (getCommit reader)
  if next.isSome then throw (IO.userError "the converted database has an extra version")
  IO.FS.rename temporary target
  if let some parent := target.parent then (← File.open parent).sync
  let index := temporary.addExtension "index"
  if ← index.pathExists then IO.FS.removeFile index
  return commits.size

end PuddingDB.History
