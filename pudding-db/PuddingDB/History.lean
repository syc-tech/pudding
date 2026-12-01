import PuddingDB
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

structure Revision where
  parent : Option String
  base : Option String
  author : String
  message : String
  changes : Array Change
  deriving ToJson, FromJson, Inhabited, Encode, Decode

def Revision.id (r : Revision) := Leancrypto.Codec.Hex.encodeString
  (Leancrypto.Sha256.hashUtf8 ("pudding-commit-v2\n" ++ (toJson r).compress))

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

def applyChanges (data : Store) (changes : Array Change) : Except String Store := do
  let mut data := data
  for c in changes do
    for v in c.remove do data := data.eraseValue c.scope v
    for v in c.add do data ← data.insertValue c.scope v
  return data

structure Journal where
  private mk ::
  private archive : Store
  private revisions : Array (String × Revision)
  private current : Store

def Journal.head (j : Journal) := j.revisions.back!.1
def Journal.data (j : Journal) := j.current

def Journal.start (snapshot := Store.empty) : Except String Journal := do
  let root : Revision := ⟨none, none, "", "Initial snapshot", diff .empty snapshot⟩
  return ⟨← Store.empty.insert root "history", #[(root.id, root)], snapshot⟩

def Journal.revision? (j : Journal) (id : String) := (j.revisions.find? (·.1 == id)).map Prod.snd

def Journal.at? (j : Journal) (id : String) : Except String (Option Store) := do
  if id == j.head then return some j.current
  let mut d := Store.empty
  for (hash, r) in j.revisions do
    d ← applyChanges d r.changes
    if hash == id then return some d
  return none

inductive Rejection where
  | unknownBase
  | invalid (message : String)
  | conflict (head : String) (scopes : Array String)
  deriving ToJson, FromJson, Repr

/-- Three-way reconciliation against an immutable base. Additions merge. Removing a root that someone
else has already removed is a conflict, unless both edits have the same result. -/
def Journal.commit (j : Journal) (author : String) (tx : Transaction) : Except Rejection Journal := do
  let some base ← (j.at? tx.base).mapError .invalid | throw .unknownBase
  if tx.strict == some true && tx.base != j.head then throw (.conflict j.head #[])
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
    let missing := add.filter (!j.current.contains c.scope ·)
    let remaining := remove.filter (j.current.contains c.scope ·)
    unless missing.isEmpty && remaining.isEmpty do
      if remaining.size != remove.size then conflicts := conflicts.push c.scope
      else changes := changes.push ⟨c.scope, missing, remaining⟩
  unless conflicts.isEmpty do throw (.conflict j.head conflicts)
  if changes.isEmpty then return j
  changes := changes.qsort fun a b => a.scope < b.scope
  let r : Revision := ⟨some j.head, some tx.base, author, tx.message, changes⟩
  let archive ← (j.archive.insert r "history").mapError .invalid
  return ⟨archive, j.revisions.push (r.id, r), ← (applyChanges j.current changes).mapError .invalid⟩

def archivePath (root : System.FilePath) := root / ".pudding" / "history.pudding"

def Journal.load (root : System.FilePath) : IO Journal := do
  unless ← (archivePath root).pathExists do
    let legacy := root / ".pudding" / "site.pudding"
    return ← IO.ofExcept <| Journal.start (← if ← legacy.pathExists then Store.load legacy else pure Store.empty)
  let archive ← Store.load (archivePath root)
  -- Read roots only. Stored user values could have the same structure as a revision.
  let records : Array Revision ← IO.ofExcept ((archive.roots "history").mapM decode)
  if records.isEmpty then throw (IO.userError "Empty revision history")
  let mut revisions := #[]
  let mut data := Store.empty
  let mut known : Std.HashSet String := {}
  let mut children : Std.HashMap (Option String) Revision := {}
  for r in records do
    if children.contains r.parent then throw (IO.userError "Forked revision history")
    children := children.insert r.parent r
  for _ in [:records.size] do
    let some r := children.get? (revisions.back?.map Prod.fst) | throw (IO.userError "Disconnected revision history")
    unless r.parent == revisions.back?.map Prod.fst &&
        (if revisions.isEmpty then r.base.isNone else r.base.any known.contains) do
      throw (IO.userError "Broken revision history")
    let id := r.id
    revisions := revisions.push (id, r)
    known := known.insert id
    data ← IO.ofExcept (applyChanges data r.changes)
  return ⟨archive, revisions, data⟩

def Journal.save (j : Journal) (root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (root / ".pudding")
  j.archive.save (archivePath root)

/-- All publishers, embedded or remote, re-read HEAD under the same OS lock. -/
def publish (root : System.FilePath) (author : String) (tx : Transaction) : IO (Except Rejection String) := do
  let dir := root / ".pudding"
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / "history.lock") .append
  lock.lock
  try
    let current ← Journal.load root
    match current.commit author tx with
    | .error e => return .error e
    | .ok next =>
      if next.head != current.head || !(← (archivePath root).pathExists) then
        -- Only our lock owner can have staged this history file before crashing.
        let staging := (archivePath root).addExtension "writing"
        if ← staging.pathExists then IO.FS.removeFile staging
        next.save root
      return .ok next.head
  finally lock.unlock

end PuddingDB.History
