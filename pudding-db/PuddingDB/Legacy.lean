import PuddingDB
import PuddingDB.Reverse
import Leancrypto.Sha2
import Leancrypto.Codec.Hex

/-! Reads the version 3 format, which stored the current state and reverse diffs. This is used only to
convert old databases, and never writes to them. -/

-- Version 3 files contain these constructor names, so these types must keep their original names.
namespace PuddingDB.History
open Lean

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

end PuddingDB.History

namespace PuddingDB.Legacy
open Lean
open History (Revision Undo Restored)

/-- Roots added to and removed from one scope. Both lists hold values, with no types. -/
structure Change where
  scope : String
  add : Array Value := #[]
  remove : Array Value := #[]
  deriving ToJson, FromJson, BEq, Inhabited, Encode, Decode

private def sha256 (text : String) : String :=
  Leancrypto.Codec.Hex.encodeString (Leancrypto.Sha256.hashUtf8 text)

def revisionId (r : Revision) := sha256 ("pudding-commit-v3\n" ++ (toJson r).compress)

private def digest (changes : Array Change) := sha256 ("pudding-changes-v1\n" ++ (toJson changes).compress)

/-- Step back to a commit's parent, checking that its reverse diff matches its forward change. -/
def revert (r : Revision) (state : Store) : Except String Store := do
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

def currentPath (root : System.FilePath) := root / ".pudding" / "current.pudding"
def historyDir (root : System.FilePath) := root / ".pudding" / "history"

/-- IDs become file names, and they can come from network requests. -/
private def validId (id : String) : Bool :=
  id.length == 64 && id.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def revisionPath (root : System.FilePath) (id : String) := historyDir root / s!"{id}.pudding"

private def headScope := "head"
private def dataPrefix := "data:"

/-- The current state. -/
structure Head where
  id : String
  state : Store

def load (root : System.FilePath) : IO Head := do
  let file ← Store.load (currentPath root)
  let #[.str id] := file.roots headScope | throw (IO.userError "invalid current commit")
  unless validId id && file.scopes.all (fun s => s == headScope || s.startsWith dataPrefix) do
    throw (IO.userError "invalid current state")
  return ⟨id, file.mapScopes fun s => if s == headScope then none else some (s.drop dataPrefix.length).toString⟩

private def readRevision (root : System.FilePath) (id : String) : IO Revision := do
  let file ← Store.load (revisionPath root id)
  let #[value] := file.roots "commit" | throw (IO.userError s!"invalid commit file {id}")
  let r : Revision ← IO.ofExcept (decode value)
  unless revisionId r == id do throw (IO.userError s!"commit file {id} does not match its ID")
  return r

/-- Every version, oldest first. Stepping back checks each commit. -/
def versions (root : System.FilePath) : IO (Array (Revision × Store)) := do
  let head ← load root
  let mut current := head.id
  let mut state := head.state
  let mut result := #[]
  repeat
    let r ← readRevision root current
    result := result.push (r, state)
    let some parent := r.parent | break
    state ← IO.ofExcept (revert r state)
    current := parent
  return result.reverse

end PuddingDB.Legacy
