import PuddingDB
import PuddingDB.Reverse
import Leancrypto.Sha2
import Leancrypto.Codec.Hex

namespace PuddingDB.History
open Lean

/-- Roots added to and removed from one scope. Both lists hold values, with no types. -/
structure Change where
  scope : String
  add : Array Value := #[]
  remove : Array Value := #[]
  deriving ToJson, FromJson, BEq, Inhabited, Encode, Decode

/-- A removed root and its position in the older state. -/
structure Restored where
  position : Nat
  value : Value
  deriving ToJson, FromJson, BEq, Inhabited, Encode, Decode

/-- A reverse diff for one scope. The last `added` roots of the newer state are the ones to drop, so
their values do not need to be stored again. -/
structure Undo where
  scope : String
  added : Nat
  restore : Array Restored
  deriving ToJson, FromJson, BEq, Inhabited, Encode, Decode

/-- One commit, stored in its own file that never changes. `changes` is a hash of the forward change. -/
structure Revision where
  parent : Option String
  base : Option String
  author : String
  message : String
  changes : String
  undo : Array Undo
  deriving ToJson, FromJson, Inhabited, Encode, Decode

private def sha256 (text : String) : String :=
  Leancrypto.Codec.Hex.encodeString (Leancrypto.Sha256.hashUtf8 text)

def Revision.id (r : Revision) := sha256 ("pudding-commit-v3\n" ++ (toJson r).compress)

private def digest (changes : Array Change) := sha256 ("pudding-changes-v1\n" ++ (toJson changes).compress)

structure Transaction where
  base : String
  message : String
  changes : Array Change
  strict : Option Bool := none
  deriving ToJson, FromJson

def diff (old next : Store) : Array Change := Id.run do
  let mut changes := #[]
  let scopes := next.scopes ++ old.scopes.filter (!next.scopes.contains ·)
  for scope in scopes.qsort (· < ·) do
    let add := (next.roots scope).filter (!old.contains scope ·)
    let remove := (old.roots scope).filter (!next.contains scope ·)
    unless add.isEmpty && remove.isEmpty do changes := changes.push ⟨scope, add, remove⟩
  return changes

/-- Apply a forward change. Also returns it in normal form, along with its reverse diff. -/
def advance (state : Store) (changes : Array Change) : Except String (Store × Array Change × Array Undo) := do
  let mut state := state
  let mut forward := #[]
  let mut undo := #[]
  for c in changes do
    let removing := Std.HashSet.ofArray c.remove
    let (roots, removed) := Reverse.edit removing.contains c.add.toList (state.roots c.scope).toList
    unless removed.length == c.remove.size do throw s!"a removed value is not a root in scope {c.scope}"
    state ← state.setRoots c.scope roots.toArray
    forward := forward.push ⟨c.scope, c.add, (removed.map Prod.snd).toArray⟩
    undo := undo.push ⟨c.scope, c.add.size, (removed.map fun (p, v) => ⟨p, v⟩).toArray⟩
  return (state, forward, undo)

def applyChanges (data : Store) (changes : Array Change) : Except String Store := do
  return (← advance data changes).1

/-- Step back to a commit's parent, checking that its reverse diff matches its forward change. -/
def Revision.revert (r : Revision) (state : Store) : Except String Store := do
  let mut state := state
  let mut forward := #[]
  for u in r.undo do
    let roots := state.roots u.scope
    unless u.added ≤ roots.size do throw "a reverse diff drops too many roots"
    let older := Reverse.undo u.added (u.restore.toList.map fun x => (x.position, x.value)) roots.toList
    forward := forward.push ⟨u.scope, roots.extract (roots.size - u.added) roots.size, u.restore.map (·.value)⟩
    state ← state.setRoots u.scope older.toArray
  unless digest forward == r.changes do throw "a reverse diff does not match its commit"
  return state

/-! ### Files

`current.pudding` holds the current state and its commit ID. Each file in `history` holds one commit.
Reading the current state never opens a commit file. -/

def currentPath (root : System.FilePath) := root / ".pudding" / "current.pudding"
def historyDir (root : System.FilePath) := root / ".pudding" / "history"

/-- IDs become file names, and they can come from network requests. -/
private def validId (id : String) : Bool :=
  id.length == 64 && id.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def revisionPath (root : System.FilePath) (id : String) := historyDir root / s!"{id}.pudding"

private def headScope := "head"
private def dataPrefix := "data:"

/-- The current state. `unsaved` holds the first commit until something is published. -/
structure Head where
  id : String
  state : Store
  unsaved : Option Revision := none

def Head.start (snapshot := Store.empty) : Head :=
  let first : Revision := ⟨none, none, "", "Initial snapshot", digest (diff .empty snapshot), #[]⟩
  ⟨first.id, snapshot, some first⟩

def Head.load (root : System.FilePath) : IO Head := do
  let dir := root / ".pudding"
  if ← (currentPath root).pathExists then
    let file ← Store.load (currentPath root)
    let #[.str id] := file.roots headScope | throw (IO.userError "invalid current commit")
    unless validId id && file.scopes.all (fun s => s == headScope || s.startsWith dataPrefix) do
      throw (IO.userError "invalid current state")
    return ⟨id, file.mapScopes fun s => if s == headScope then none else some (s.drop dataPrefix.length).toString, none⟩
  let older := dir / "history.pudding"
  if ← older.pathExists then
    throw (IO.userError s!"{older} uses an older history format, which this version cannot read. Move it aside, then run `pudding import` to rebuild pages from their sources.")
  -- A crash during the first publish can leave one commit file. More than one means the state was lost.
  if ← (historyDir root).pathExists then
    let commits := (← (historyDir root).readDir).filter (·.fileName.endsWith ".pudding")
    if commits.size > 1 then
      throw (IO.userError s!"{currentPath root} is missing, but there are saved commits. Restore it from a backup.")
  let legacy := dir / "site.pudding"
  return Head.start (← if ← legacy.pathExists then Store.load legacy else pure Store.empty)

private def readRevision (root : System.FilePath) (id : String) : IO Revision := do
  let file ← Store.load (revisionPath root id)
  let #[value] := file.roots "commit" | throw (IO.userError s!"invalid commit file {id}")
  let r : Revision ← IO.ofExcept (decode value)
  unless r.id == id do throw (IO.userError s!"commit file {id} does not match its ID")
  return r

/-- A commit and its state. This steps back from the current state, so the cost depends only on how far
back the commit is. Commits that are not part of the current history are unknown. -/
def Head.at? (head : Head) (root : System.FilePath) (id : String) : IO (Option (Revision × Store)) := do
  if let some first := head.unsaved then
    return if id == head.id then some (first, head.state) else none
  unless validId id && (← (revisionPath root id).pathExists) do return none
  let mut current := head.id
  let mut state := head.state
  repeat
    let r ← readRevision root current
    if current == id then return some (r, state)
    let some parent := r.parent | return none
    state ← IO.ofExcept (r.revert state)
    current := parent
  return none

/-- Like `at?`, but reading the current state opens no commit files. -/
def Head.state? (head : Head) (root : System.FilePath) (id : String) : IO (Option Store) := do
  if id == head.id then return some head.state
  return (← head.at? root id).map Prod.snd

inductive Rejection where
  | unknownBase
  | invalid (message : String)
  | conflict (head : String) (scopes : Array String)
  deriving ToJson, FromJson, Repr

/-- Three-way reconciliation against an immutable base. Additions merge. Removing a root that someone
else has already removed is a conflict, unless both edits have the same result. Returns the changes
still to be made. -/
def Head.reconcile (head : Head) (base : Store) (tx : Transaction) : Except Rejection (Array Change) := do
  let mut touched : Std.HashSet String := {}
  let mut conflicts := #[]
  let mut changes := #[]
  for c in tx.changes do
    if c.scope.isEmpty || touched.contains c.scope then throw (.invalid "Invalid or repeated scope")
    touched := touched.insert c.scope
    unless (c.add ++ c.remove).all Value.canonical do throw (.invalid "Value is not in canonical form")
    let added := Std.HashSet.ofArray c.add
    let removed := Std.HashSet.ofArray c.remove
    if added.size != c.add.size || removed.size != c.remove.size || c.add.any removed.contains then
      throw (.invalid "Repeated or contradictory root value")
    -- Only differences from the base count as edits.
    let add := c.add.filter (!base.contains c.scope ·)
    let remove := c.remove.filter (base.contains c.scope ·)
    let missing := add.filter (!head.state.contains c.scope ·)
    let remaining := remove.filter (head.state.contains c.scope ·)
    unless missing.isEmpty && remaining.isEmpty do
      if remaining.size != remove.size then conflicts := conflicts.push c.scope
      else changes := changes.push ⟨c.scope, missing, remaining⟩
  unless conflicts.isEmpty do throw (.conflict head.id conflicts)
  return changes.qsort fun a b => a.scope < b.scope

/-- Only the lock owner writes, so an existing staging file was left by a crash. -/
private def writeStore (path : System.FilePath) (store : Store) : IO Unit := do
  let staging := path.addExtension "writing"
  if ← staging.pathExists then IO.FS.removeFile staging
  store.save path

private def writeRevision (root : System.FilePath) (r : Revision) : IO Unit := do
  IO.FS.createDirAll (historyDir root)
  writeStore (revisionPath root r.id) (← IO.ofExcept (Store.empty.insert r "commit"))

private def writeCurrent (root : System.FilePath) (id : String) (state : Store) : IO Unit := do
  let file := state.mapScopes fun s => some (dataPrefix ++ s)
  writeStore (currentPath root) (← IO.ofExcept (file.insertValue headScope (.str id)))

/-- All publishers, embedded or remote, read the current commit again under the same OS lock. Each commit
file is written before `current.pudding` is replaced. A crash between the two leaves an unused file. -/
def publish (root : System.FilePath) (author : String) (tx : Transaction) : IO (Except Rejection String) := do
  let dir := root / ".pudding"
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / "history.lock") .append
  lock.lock
  try
    let head ← Head.load root
    let some base ← head.state? root tx.base | return .error .unknownBase
    if tx.strict == some true && tx.base != head.id then return .error (.conflict head.id #[])
    match head.reconcile base tx with
    | .error e => return .error e
    | .ok changes =>
      match advance head.state changes with
      | .error e => return .error (.invalid e)
      | .ok (state, forward, undo) =>
        if let some first := head.unsaved then
          writeRevision root first
          writeCurrent root head.id head.state
        if changes.isEmpty then return .ok head.id
        let r : Revision := ⟨some head.id, some tx.base, author, tx.message, digest forward, undo⟩
        writeRevision root r
        writeCurrent root r.id state
        return .ok r.id
  finally lock.unlock

end PuddingDB.History
