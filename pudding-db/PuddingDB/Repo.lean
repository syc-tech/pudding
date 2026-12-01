import PuddingDB.Tree
import PuddingDB.Value

/-! Versioned values, stored as content-addressed triples.

A state links each scope to a set of members and a map of named pointers. Objects never change. Moving a
pointer makes a new state that shares everything else, and the log's tip is the only record that is
overwritten. Every commit links to its state and to the previous commit, so no version needs replaying. -/

namespace PuddingDB.Repo
open Merkle Log

private def fail (message : String) : IO α := throw (IO.userError message)

/-! ### Values -/

/-- Store a value once. `older` suggests what it replaces, so that it and its arguments can fall back. -/
partial def putValue (log : Log) (value : Value) (older : Option Link := none) : IO Stored := do
  match value with
  | .str s => log.putAtom ⟨.str, s⟩
  | .int n => log.putAtom ⟨.int, toString n⟩
  | .seq items =>
    let edges ← items.toList.zipIdx.mapM fun (item, i) => return (Atom.mk .item (toString i), item)
    node ⟨.seq, ""⟩ edges
  | .ctor name args => node ⟨.ctor, name⟩ (args.toList.map fun (key, arg) => (Atom.mk .arg key, arg))
where
  node (head : Atom) (args : List (Atom × Value)) : IO Stored := do
    let base ← match older with
      | some (.at offset) =>
        if (← log.atom? (.at offset)).isSome then pure none
        else pure (some (offset, Std.HashMap.ofList (← log.node offset).edges))
      | _ => pure none
    let mut edges := [(← log.putAtom ⟨.head, ""⟩, ← log.putAtom head)]
    for (key, arg) in args do
      let edge ← log.putAtom key
      edges := (edge, ← putValue log arg (base.bind fun (_, old) => old[edge.link]?)) :: edges
    log.putNode edges (base.map Prod.fst)

/-- Rebuild a value from its constructor and its other edges, which can be in any order. -/
def assemble (head : Option Atom) (edges : List (Atom × Value)) : IO Value := do
  match head with
  | some ⟨.ctor, name⟩ =>
    let value := Value.make name (edges.map fun (edge, arg) => (edge.text, arg)).toArray
    unless edges.all (·.1.kind == .arg) && value.canonical do fail "damaged database: invalid arguments"
    return value
  | some ⟨.seq, _⟩ =>
    let items ← edges.mapM fun (edge, item) => do
      let (.item, some i) := (edge.kind, edge.text.toNat?) | fail "damaged database: invalid position"
      return (i, item)
    let sorted := items.toArray.qsort fun a b => a.1 < b.1
    unless sorted.map Prod.fst == Array.range sorted.size do fail "damaged database: invalid sequence"
    return .seq (sorted.map Prod.snd)
  | _ => fail "damaged database: a value has no constructor"

partial def getValue (log : Log) (link : Link) : IO Value := do
  match ← log.atom? link, link with
  | some ⟨.str, s⟩, _ => return .str s
  | some ⟨.int, s⟩, _ => match s.toInt? with
    | some n => return .int n
    | none => fail "damaged database: invalid integer"
  | none, .at offset =>
    let mut head := none
    let mut args := []
    for (edge, child) in (← log.node offset).edges do
      let some atom ← log.atom? edge | fail "damaged database: invalid edge"
      if atom.kind == .head then head := ← log.atom? child
      else args := (atom, ← getValue log child) :: args
    assemble head args
  | _, _ => fail "damaged database: not a value"

/-! ### Changes -/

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
  deriving BEq, Inhabited, Repr, Lean.ToJson, Lean.FromJson

/-- Move a named pointer, or delete it if there is no target. -/
structure Move where
  scope : String
  name : String
  target : Option Target
  deriving Inhabited, Lean.ToJson, Lean.FromJson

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

private def info (name : String) : Atom := ⟨.info, name⟩

private def edgesOf (log : Log) (link : Link) : IO (Array (Atom × Link)) := do
  let .at offset := link | fail "damaged database: expected a node"
  (← log.node offset).edges.toArray.mapM fun (edge, child) => do
    let some atom ← log.atom? edge | fail "damaged database: invalid edge"
    return (atom, child)

private def child? (edges : Array (Atom × Link)) (atom : Atom) : Option Link :=
  (edges.find? (·.1 == atom)).map Prod.snd

def getCommit (log : Log) (link : Link) : IO Commit := do
  let edges ← edgesOf log link
  let text := fun name => do
    let some link := child? edges (info name) | fail "damaged database: invalid commit"
    let some ⟨.str, text⟩ ← log.atom? link | fail "damaged database: invalid commit"
    return text
  let some state := child? edges (info "state") | fail "damaged database: invalid commit"
  return ⟨← log.hash link, link, ← log.stored state, child? edges (info "previous"), child? edges (info "base"), ← text "author", ← text "message"⟩

def head? (log : Log) : IO (Option Commit) := do
  let tip ← log.tip
  if tip.commit == 0 then return none
  let commit ← getCommit log (.at tip.commit)
  unless commit.hash == tip.hash do fail "damaged database: the current commit has the wrong hash"
  return some commit

private def root? (log : Log) (state : Option Stored) (atom : Atom) : IO (Option Stored) := do
  let some state := state | return none
  (child? (← edgesOf log state.link) atom).mapM log.stored

/-- The scopes that have members or pointers, in name order. -/
def scopes (log : Log) (commit : Commit) : IO (Array String) := do
  let names := (← edgesOf log commit.state.link).map (·.1.text)
  return (Std.HashSet.ofArray names).toArray.qsort (· < ·)

/-- The members of a scope, in no particular order. -/
def members (log : Log) (commit : Commit) (scope : String) : IO (Array Value) := do
  let root ← root? log (some commit.state) ⟨.members, scope⟩
  (← Tree.entries log root).mapM fun e => getValue log e.child.link

def contains (log : Log) (commit : Commit) (scope : String) (value : Hash) : IO Bool := do
  return (← Tree.find? log (← root? log (some commit.state) ⟨.members, scope⟩) value).isSome

private def getTarget (log : Log) (link : Link) : IO Target := do
  let edges ← edgesOf log link
  let some value := child? edges (info "target") | fail "damaged database: invalid pointer"
  return ⟨← getValue log value, ← (child? edges (info "layout")).mapM (getValue log)⟩

/-- Read one pointer. This reads only the path to it, however many pointers there are. -/
def pointer? (log : Log) (commit : Commit) (scope name : String) : IO (Option Target) := do
  let root ← root? log (some commit.state) ⟨.pointers, scope⟩
  (← Tree.find? log root (atomHash ⟨.pointer, name⟩)).mapM fun e => getTarget log e.child.link

/-- Every pointer in a scope, in name order. -/
def pointers (log : Log) (commit : Commit) (scope : String) : IO (Array (String × Target)) := do
  let root ← root? log (some commit.state) ⟨.pointers, scope⟩
  let result ← (← Tree.entries log root).mapM fun e => do
    let some ⟨.pointer, name⟩ ← log.atom? e.edge.link | fail "damaged database: invalid pointer"
    return (name, ← getTarget log e.child.link)
  return result.qsort fun a b => a.1 < b.1

/-- The stored objects that make up a scope: its members and pointer targets, but not layouts. -/
def scopeObjects (log : Log) (commit : Commit) (scope : String) : IO (Array Stored) := do
  let members ← Tree.entries log (← root? log (some commit.state) ⟨.members, scope⟩)
  let pointers ← Tree.entries log (← root? log (some commit.state) ⟨.pointers, scope⟩)
  let targets ← pointers.mapM fun e => do
    let some value := child? (← edgesOf log e.child.link) (info "target") | fail "damaged database: invalid pointer"
    log.stored value
  return members.map (·.child) ++ targets

/-- The hash of the object a pointer refers to, without its layout. -/
def targetHash? (log : Log) (commit : Commit) (scope name : String) : IO (Option Hash) := do
  let root ← root? log (some commit.state) ⟨.pointers, scope⟩
  let some entry ← Tree.find? log root (atomHash ⟨.pointer, name⟩) | return none
  (child? (← edgesOf log entry.child.link) (info "target")).mapM log.hash

/-- For each new object, suggest a removed object with the same constructor that shares the most arguments. -/
private def replacements (add remove : Array Value) : Array (Option Value) := Id.run do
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

private def applyChange (log : Log) (root : Option Stored) (c : Change) : IO (Option Stored) := do
  unless (c.add ++ c.remove).all Value.canonical do fail "a value is not in canonical form"
  let removed ← c.remove.mapM (putValue log ·)
  for r in removed do
    if (← Tree.find? log root r.hash).isNone then fail s!"a removed value is not in scope {c.scope}"
  let links := Std.HashMap.ofList (c.remove.zip removed).toList
  let added ← (c.add.zip (replacements c.add c.remove)).mapM fun (value, old) => do
    putValue log value (old.bind fun old => (links[old]?).map Stored.link)
  let hashes := (added ++ removed).map Stored.hash
  if (Std.HashSet.ofArray hashes).size != hashes.size then fail "a value is repeated in one change"
  for a in added do
    if (← Tree.find? log root a.hash).isSome then fail s!"an added value is already in scope {c.scope}"
  let edge ← log.putAtom Tree.memberAtom
  Tree.update log root (removed.map Stored.hash) (added.map fun a => ⟨edge, a⟩)

private def applyMoves (log : Log) (root : Option Stored) (moves : Array Move) : IO (Option Stored) := do
  let mut remove := #[]
  let mut add := #[]
  for move in moves do
    let edge ← log.putAtom ⟨.pointer, move.name⟩
    let old ← Tree.find? log root edge.hash
    match move.target with
    | none =>
      if old.isNone then fail s!"there is no pointer named {move.name}"
      remove := remove.push edge.hash
    | some target =>
      unless target.value.canonical && target.layout.all Value.canonical do fail "a value is not in canonical form"
      let before ← match old with
        | some e => edgesOf log e.child.link
        | none => pure #[]
      let value ← putValue log target.value (child? before (info "target"))
      let mut edges := [(← log.putAtom (info "target"), value)]
      if let some layout := target.layout then
        edges := (← log.putAtom (info "layout"), ← putValue log layout (child? before (info "layout"))) :: edges
      add := add.push ⟨edge, ← log.putNode edges⟩
  Tree.update log root remove add

private def build (log : Log) (author message : String) (changes : Array Change) (moves : Array Move)
    (base : Option Link) : IO Stored := do
  let head ← head? log
  let state := head.map (·.state)
  let mut roots : Std.HashMap Atom Stored := {}
  if let some state := state then
    for (atom, link) in ← edgesOf log state.link do roots := roots.insert atom (← log.stored link)
  let mut touched : Std.HashSet Atom := {}
  for c in changes do
    let atom : Atom := ⟨.members, c.scope⟩
    if touched.contains atom then fail s!"scope {c.scope} is repeated"
    touched := touched.insert atom
    let next ← applyChange log roots[atom]? c
    roots := roots.alter atom fun _ => next
  let mut named : Std.HashSet (String × String) := {}
  let mut byScope : Std.HashMap String (Array Move) := {}
  for move in moves do
    if named.contains (move.scope, move.name) then fail s!"pointer {move.name} is repeated"
    named := named.insert (move.scope, move.name)
    byScope := byScope.alter move.scope fun ms => some ((ms.getD #[]).push move)
  for (scope, moves) in byScope do
    let atom : Atom := ⟨.pointers, scope⟩
    let next ← applyMoves log roots[atom]? moves
    roots := roots.alter atom fun _ => next
  let older := match state with
    | some ⟨.at offset, _⟩ => some offset
    | _ => none
  let state ← log.putNode (← roots.toList.mapM fun (atom, root) => return (← log.putAtom atom, root)) older
  let mut edges := [(← log.putAtom (info "state"), state),
    (← log.putAtom (info "author"), ← log.putAtom ⟨.str, author⟩),
    (← log.putAtom (info "message"), ← log.putAtom ⟨.str, message⟩)]
  if head.isSome then
    edges := (← log.putAtom (info "previous"), ← log.stored (.at (← log.tip).commit)) :: edges
  if let some base := base then
    edges := (← log.putAtom (info "base"), ← log.stored base) :: edges
  log.putNode edges

/-- Apply every change and pointer move together, or none of them. -/
def commit (log : Log) (author message : String) (changes : Array Change := #[]) (moves : Array Move := #[])
    (base : Option Link := none) : IO Commit := do
  let stored ← try build log author message changes moves base catch e =>
    log.rollback
    throw e
  log.publish stored
  getCommit log stored.link

end PuddingDB.Repo
