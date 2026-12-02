import PuddingDB.Fields
import PuddingDB.Tree
import PuddingDB.Values

/-! Versions, changes to them, and commits. The database runs this code, and the theorems in
`StateProofs` are about this same code.

A state links each scope to a set of members and a map of named pointers. Objects never change. Every
commit links to its state and to the previous commit, so no version needs replaying. -/

namespace PuddingDB.Repo
open Merkle Log

/-! ### What a commit means -/

/-- Values to add to and remove from a scope's unordered set of members. -/
structure Change where
  scope : String
  add : Array Value := #[]
  remove : Array Value := #[]
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson

/-- What a pointer refers to. `layout` holds anything that is not part of the object's identity, such as
order, whitespace and comments. Different layouts can share one object. -/
structure Target where
  value : Value
  layout : Option Value := none
  deriving DecidableEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

def Target.canonical (t : Target) : Bool := t.value.canonical && t.layout.all Value.canonical

/-- Move a named pointer, or delete it if there is no target. -/
structure Move where
  scope : String
  name : String
  target : Option Target
  deriving Inhabited, Lean.ToJson, Lean.FromJson

/-- The meaning of a version: each scope's members, and what each of its pointers refers to. -/
@[ext] structure State where
  members : String → Value → Prop
  pointer : String → String → Option Target

def State.empty : State := ⟨fun _ _ => False, fun _ _ => none⟩

/-- Exactly what a commit changes. Anything that it does not mention stays the same. -/
def State.after (old : State) (changes : List Change) (moves : List Move) : State where
  members scope v :=
    (old.members scope v ∧ ¬ ∃ c ∈ changes, c.scope = scope ∧ v ∈ c.remove) ∨
      ∃ c ∈ changes, c.scope = scope ∧ v ∈ c.add
  pointer scope name := match moves.find? fun m => m.scope == scope && m.name == name with
    | some m => m.target
    | none => old.pointer scope name

/-- What must be true for a commit to succeed. -/
structure State.Allows (old : State) (changes : List Change) (moves : List Move) : Prop where
  scopes : (changes.map Change.scope).Nodup
  removed : ∀ c ∈ changes, ∀ v ∈ c.remove, old.members c.scope v
  added : ∀ c ∈ changes, ∀ v ∈ c.add, ¬ old.members c.scope v
  names : (moves.map fun m => (m.scope, m.name)).Nodup
  deleted : ∀ m ∈ moves, m.target = none → (old.pointer m.scope m.name).isSome

/-- `base` is the commit that the author started from, which can be older than `previous`. -/
structure Commit where
  hash : Hash
  link : Link
  state : Stored
  previous : Option Link
  base : Option Link
  author : String
  message : String
  deriving Inhabited

/-! ### Helpers -/

def info (name : String) : Atom := ⟨.info, name⟩

def distinctFrom [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && distinctFrom xs (seen.insert x)

/-- Check that nothing is repeated, in one pass. -/
def distinct [BEq α] [Hashable α] (xs : List α) : Bool := distinctFrom xs ∅

/-- For each new object, suggest a removed object with the same constructor that shares the most
arguments. This only affects storage, so nothing needs to be proved about it. -/
def replacements (add remove : Array Value) : Array (Option Value) := Id.run do
  let mut owners : Std.HashMap (String × String × Value) (Array Nat) := {}
  for h : i in [0:remove.size] do
    if let .ctor name args := remove[i] then
      for (key, arg) in args do
        owners := owners.alter (name, key, arg) fun ids => some ((ids.getD #[]).push i)
  return add.map fun value => Id.run do
    let .ctor name args := value | return none
    let mut votes : Std.HashMap Nat Nat := {}
    for (key, arg) in args do
      let ids := owners.getD (name, key, arg) #[]
      -- An argument shared by many objects says little about which one was replaced.
      if ids.size ≤ 8 then
        for i in ids do votes := votes.alter i fun n => some (n.getD 0 + 1)
    let best := votes.fold (init := none) fun best i n =>
      if best.all fun (_, m) => m < n then some (i, n) else best
    return best.bind fun (i, _) => remove[i]?

/-- Each scope's moves, in order. -/
def byScope (moves : List Move) : Std.HashMap String (List Move) :=
  moves.foldr (fun m groups => groups.alter m.scope fun ms => some (m :: ms.getD [])) ∅

section
variable {m : Type → Type} [Monad m]

@[specialize] def require (store : Store m) (ok : Bool) (message : String) : m PUnit :=
  if ok then return else store.fail message

/-! ### Reading -/

@[specialize] def root? (store : Store m) (state : Stored) (slot : Atom) : m (Option Stored) := do
  return (← readFields store state.link).lookup slot

/-- The scopes that have members or pointers. One that has both is listed twice. -/
@[specialize] def readScopes (store : Store m) (state : Stored) : m (List String) := do
  return (← readFields store state.link).map (·.1.text)

/-- The members of a scope, in no particular order. -/
@[specialize] def readMembers (store : Store m) (state : Stored) (scope : String) : m (List Value) := do
  let root ← root? store state ⟨.members, scope⟩
  (← Tree.entries store root).mapM fun e => getValue store e.child.link

@[specialize] def hasMember (store : Store m) (state : Stored) (scope : String) (value : Hash) : m Bool := do
  let root ← root? store state ⟨.members, scope⟩
  return (← Tree.find? store root (Tree.hashKey value)).isSome

@[specialize] def readTarget (store : Store m) (link : Link) : m Target := do
  let fields ← readFields store link
  let some value := fields.lookup (info "target") | store.fail "damaged database: invalid pointer"
  let value ← getValue store value.link
  match fields.lookup (info "layout") with
  | none => return ⟨value, none⟩
  | some layout => return ⟨value, some (← getValue store layout.link)⟩

/-- Find a pointer's entry. Its name is compared, not only its key. -/
@[specialize] def findPointer (store : Store m) (state : Stored) (scope name : String) : m (Option Tree.Entry) := do
  let root ← root? store state ⟨.pointers, scope⟩
  let some entry ← Tree.find? store root (Tree.nameKey name) | return none
  let found ← store.atom? entry.edge.link
  return if found = some ⟨.pointer, name⟩ then some entry else none

/-- Read one pointer. This reads only the path to it, however many pointers there are. -/
@[specialize] def readPointer (store : Store m) (state : Stored) (scope name : String) : m (Option Target) := do
  let some entry ← findPointer store state scope name | return none
  return some (← readTarget store entry.child.link)

/-- Every pointer in a scope, in no particular order. -/
@[specialize] def readPointers (store : Store m) (state : Stored) (scope : String) : m (List (String × Target)) := do
  let root ← root? store state ⟨.pointers, scope⟩
  (← Tree.entries store root).mapM fun e => do
    let some ⟨.pointer, name⟩ ← store.atom? e.edge.link | store.fail "damaged database: invalid pointer"
    return (name, ← readTarget store e.child.link)

/-- The pointers whose names start with a prefix, in no particular order. Only the subtree that holds them
is read, since a pointer's key is its name. -/
@[specialize] def readPointersUnder (store : Store m) (state : Stored) (scope pre : String) : m (List (String × Target)) := do
  let root ← root? store state ⟨.pointers, scope⟩
  (← Tree.under store root (NameKey.nameDigits pre)).mapM fun e => do
    let some ⟨.pointer, name⟩ ← store.atom? e.edge.link | store.fail "damaged database: invalid pointer"
    return (name, ← readTarget store e.child.link)

/-- The object that a stored target refers to, without its layout. -/
@[specialize] def targetObject (store : Store m) (link : Link) : m Stored := do
  let some value := (← readFields store link).lookup (info "target") | store.fail "damaged database: invalid pointer"
  return value

/-- The stored objects that make up a scope: its members and pointer targets, but not layouts. -/
@[specialize] def readObjects (store : Store m) (state : Stored) (scope : String) : m (List Stored) := do
  let members ← Tree.entries store (← root? store state ⟨.members, scope⟩)
  let pointers ← Tree.entries store (← root? store state ⟨.pointers, scope⟩)
  return members.map (·.child) ++ (← pointers.mapM fun e => targetObject store e.child.link)

@[specialize] def readText (store : Store m) (fields : Fields) (name : String) : m String := do
  let some text := fields.lookup (info name) | store.fail "damaged database: invalid commit"
  let some ⟨.str, text⟩ ← store.atom? text.link | store.fail "damaged database: invalid commit"
  return text

@[specialize] def readCommit (store : Store m) (link : Link) : m Commit := do
  let self ← store.stored link
  let fields ← readFields store link
  let some state := fields.lookup (info "state") | store.fail "damaged database: invalid commit"
  return {
    hash := self.hash, link, state
    previous := (fields.lookup (info "previous")).map (·.link)
    base := (fields.lookup (info "base")).map (·.link)
    author := ← readText store fields "author"
    message := ← readText store fields "message" }

/-! ### Changing -/

/-- Everything is found by its hash. These checks also compare where it is stored, which is the same only
if it is the same object. So if two hashes are ever equal, this fails and changes nothing else. -/
@[specialize] def applyChange (store : Store m) (c : Change) (root : Option Stored) : m (Option Stored) := do
  require store ((c.add.toList ++ c.remove.toList).all Value.canonical) "a value is not in canonical form"
  let removed ← c.remove.toList.mapM fun v => putValue store v
  removed.forM fun r => do
    let some e ← Tree.find? store root (Tree.hashKey r.hash) | store.fail s!"a removed value is not in scope {c.scope}"
    require store (e.child = r) "two different values have the same hash"
  let links := Std.HashMap.ofList (c.remove.toList.zip removed)
  let suggested := replacements c.add c.remove
  let added ← c.add.toList.zipIdx.mapM fun (v, i) =>
    putValue store v (suggested[i]?.join.bind fun old => links[old]?.map Stored.link)
  require store (distinct ((added ++ removed).map Stored.hash)) "a value is repeated in one change"
  added.forM fun a => do
    let found ← Tree.find? store root (Tree.hashKey a.hash)
    require store found.isNone s!"an added value is already in scope {c.scope}"
  let edge ← store.putAtom Tree.memberAtom
  Tree.update store root (removed.map (Tree.hashKey ·.hash)) (added.map fun a => ⟨edge, a, Tree.hashKey a.hash⟩)

@[specialize] def putTarget (store : Store m) (target : Target) (older : Option Link) : m Stored := do
  let base ← olderNode store older
  let suggest := fun (edge : Stored) => base.bind fun (_, old) => old[edge.link]?
  let edge ← store.putAtom (info "target")
  let value ← putValue store target.value (suggest edge)
  match target.layout with
  | none => putFields store [(info "target", value)]
  | some layout =>
    let edge ← store.putAtom (info "layout")
    let layout ← putValue store layout (suggest edge)
    putFields store [(info "layout", layout), (info "target", value)]

@[specialize] def applyMove (store : Store m) (root : Option Stored) (move : Move) : m (Stored × Option Stored) := do
  require store (Tree.validName move.name) s!"a pointer name has at most {Tree.maxName} bytes and no zero byte"
  let edge ← store.putAtom ⟨.pointer, move.name⟩
  require store (edge.hash ≠ Tree.memberHash) "two different names have the same hash"
  let old ← Tree.find? store root (Tree.nameKey move.name)
  require store (old.all fun e => e.edge = edge) "two different names have the same key"
  match move.target with
  | none =>
    require store old.isSome s!"there is no pointer named {move.name}"
    return (edge, none)
  | some target =>
    require store target.canonical "a value is not in canonical form"
    return (edge, some (← putTarget store target (old.map (·.child.link))))

@[specialize] def applyMoves (store : Store m) (moves : List Move) (root : Option Stored) : m (Option Stored) := do
  let moved ← moves.mapM (applyMove store root)
  require store (distinct (moved.map (·.1.hash))) "a pointer is repeated"
  require store (distinct (moves.map (Tree.nameKey ·.name))) "a pointer is repeated"
  Tree.update store root (moves.map (Tree.nameKey ·.name))
    ((moves.zip moved).filterMap fun (m, edge, child) => child.map fun child => ⟨edge, child, Tree.nameKey m.name⟩)

abbrev Roots := Std.HashMap Atom Stored

/-- Replace the tree in each of these slots. -/
@[specialize] def applyEdits : List (Atom × (Option Stored → m (Option Stored))) → Roots → m Roots
  | [], roots => return roots
  | (slot, edit) :: rest, roots => do
    let next ← edit roots[slot]?
    applyEdits rest (roots.alter slot fun _ => next)

@[specialize] def readRoots (store : Store m) : Option Commit → m Roots
  | none => return ∅
  | some head => return .ofList (← readFields store head.state.link)

@[specialize] def storedLink (store : Store m) : Option Link → m (Option Stored)
  | none => return none
  | some link => return some (← store.stored link)

def commitFields (state author message : Stored) (previous base : Option Stored) : Fields :=
  [(info "state", state), (info "author", author), (info "message", message)] ++
    (previous.map (info "previous", ·)).toList ++ (base.map (info "base", ·)).toList

/-- Store a new commit that applies every change and pointer move to `head`. -/
@[specialize] def makeCommit (store : Store m) (head : Option Commit) (author message : String)
    (changes : List Change) (moves : List Move) (base : Option Link) : m Stored := do
  require store (distinct (changes.map Change.scope)) "a scope is repeated"
  let roots ← readRoots store head
  let roots ← applyEdits
    (changes.map (fun c => (⟨.members, c.scope⟩, applyChange store c)) ++
      (byScope moves).toList.map fun (scope, moves) => (⟨.pointers, scope⟩, applyMoves store moves)) roots
  let older := match head with
    | some { state := ⟨.at offset, _⟩, .. } => some offset
    | _ => none
  let state ← putFields store roots.toList older
  let author ← store.putAtom ⟨.str, author⟩
  let message ← store.putAtom ⟨.str, message⟩
  let base ← storedLink store base
  putFields store (commitFields state author message (head.map fun c => ⟨c.link, c.hash⟩) base)

end
end PuddingDB.Repo
