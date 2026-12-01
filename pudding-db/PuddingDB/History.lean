import PuddingDB
import PuddingDB.Repo
import PuddingDB.View
import PuddingDB.Legacy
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

def Version.id (v : Version) : String := (v.commit.map fun c => hexId c.hash).getD emptyId

/-- The members of every scope, or only those of the scopes the caller may see. -/
def Version.state (v : Version) (visible : String → Bool := fun _ => true) : IO Store := do
  let some log := v.log | return .empty
  let some commit := v.commit | return .empty
  let mut state := Store.empty
  for scope in (← scopes log commit).filter visible do
    for value in ← members log commit scope do state ← IO.ofExcept (state.insertValue scope value)
  return state

/-- What a caller may query in this version. -/
def Version.view (v : Version) (visible : String → Bool) : IO View := do
  match v.log, v.commit with
  | some log, some commit => View.load log commit visible
  | _, _ => return {}

def Version.pointer? (v : Version) (scope name : String) : IO (Option Target) := do
  match v.log, v.commit with
  | some log, some commit => Repo.pointer? log commit scope name
  | _, _ => return none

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

/-- Three-way reconciliation against an immutable base. Additions merge. Removing a member that someone
else has already removed is a conflict, unless both edits have the same result. Returns the changes
still to be made. -/
def reconcile (headId : String) (head base : Store) (proposed : Array Change) :
    Except Rejection (Array Change) := do
  let mut touched : Std.HashSet String := {}
  let mut conflicts := #[]
  let mut changes := #[]
  for c in proposed do
    if c.scope.isEmpty || touched.contains c.scope then throw (.invalid "Invalid or repeated scope")
    touched := touched.insert c.scope
    unless (c.add ++ c.remove).all Value.canonical do throw (.invalid "Value is not in canonical form")
    let added := Std.HashSet.ofArray c.add
    let removed := Std.HashSet.ofArray c.remove
    if added.size != c.add.size || removed.size != c.remove.size || c.add.any removed.contains then
      throw (.invalid "Repeated or contradictory member")
    -- Only differences from the base count as edits.
    let add := c.add.filter (!base.contains c.scope ·)
    let remove := c.remove.filter (base.contains c.scope ·)
    let missing := add.filter (!head.contains c.scope ·)
    let remaining := remove.filter (head.contains c.scope ·)
    unless missing.isEmpty && remaining.isEmpty do
      if remaining.size != remove.size then conflicts := conflicts.push c.scope
      else changes := changes.push ⟨c.scope, missing, remaining⟩
  unless conflicts.isEmpty do throw (.conflict headId conflicts)
  return changes.qsort fun a b => a.scope < b.scope

/-- A pointer move conflicts if someone else has moved that pointer since the base, unless it now has the
same target. Returns the moves still to be made. -/
def reconcileMoves (head base : Version) (proposed : Array Move) : IO (Except Rejection (Array Move)) := do
  let mut touched : Std.HashSet (String × String) := {}
  let mut conflicts := #[]
  let mut moves := #[]
  for m in proposed do
    if m.scope.isEmpty || m.name.isEmpty || touched.contains (m.scope, m.name) then
      return .error (.invalid "Invalid or repeated pointer")
    touched := touched.insert (m.scope, m.name)
    unless m.target.all fun t => t.value.canonical && t.layout.all Value.canonical do
      return .error (.invalid "Value is not in canonical form")
    let before ← base.pointer? m.scope m.name
    let now ← head.pointer? m.scope m.name
    if m.target != before && m.target != now then
      if before != now then
        unless conflicts.contains m.scope do conflicts := conflicts.push m.scope
      else moves := moves.push m
  unless conflicts.isEmpty do return .error (.conflict head.id conflicts)
  return .ok moves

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
    let state ← head.state
    let baseState ← if base.id == head.id then pure state else base.state
    let changes := reconcile head.id state baseState tx.changes
    let moves ← reconcileMoves head base (tx.moves.getD #[])
    match changes, moves with
    | .error (.conflict id a), .error (.conflict _ b) =>
      return .error (.conflict id (a ++ b.filter (!a.contains ·)))
    | .error e, _ | _, .error e => return .error e
    | .ok changes, .ok moves =>
      if changes.isEmpty && moves.isEmpty then return .ok head.id
      let log ← Log.open (currentPath root) (writable := true)
      let commit ← Repo.commit log author tx.message changes moves (base.commit.map (·.link))
      return .ok (hexId commit.hash)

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
