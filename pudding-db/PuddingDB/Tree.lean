import PuddingDB.Log

/-! Hash trees made of ordinary triples. A tree's shape depends only on its contents, so equal contents
have one hash, however they were reached. An update adds nodes only along the paths that change.

A leaf holds up to 16 triples, and a branch has up to 16 children, chosen by the next 4 bits of the key.
In a set, the key is the member's hash. In a pointer map, it is the hash of the pointer's name. -/

namespace PuddingDB.Tree
open Merkle Log

def maxLeaf := 16

structure Entry where
  edge : Stored
  child : Stored
  deriving Inhabited

def memberAtom : Atom := ⟨.member, ""⟩

private def entryOf (log : Log) (edge : Log.Edge) : IO Entry := do
  return ⟨← log.stored edge.1, ← log.stored edge.2⟩

/-- A member edge is the same for every member, so a set uses the member's own hash as the key. -/
private def Entry.key (e : Entry) : Hash := if e.edge.link == .atom memberAtom then e.child.hash else e.edge.hash

private def digit (key : Hash) (depth : Nat) : Nat := (key >>> (252 - 4 * depth)) % 16

private def branchAtom (digit : Nat) : Atom := ⟨.branch, toString digit⟩

/-- The children of a branch by digit, or `none` for a leaf. -/
private def branches? (log : Log) (edges : List Log.Edge) : IO (Option (Array (Option Stored))) := do
  let some (first, _) := edges.head? | return none
  let some ⟨.branch, _⟩ ← log.atom? first | return none
  let mut children := Array.replicate 16 none
  for (edge, child) in edges do
    let some ⟨.branch, text⟩ ← log.atom? edge | throw (IO.userError "damaged database: invalid branch")
    let some d := text.toNat? | throw (IO.userError "damaged database: invalid branch")
    unless d < 16 do throw (IO.userError "damaged database: invalid branch")
    children := children.set! d (some (← log.stored child))
  return some children

private def offset (s : Stored) : IO Nat :=
  match s.link with
  | .at offset => return offset
  | .atom _ => throw (IO.userError "damaged database: expected a tree node")

private def putBranch (log : Log) (children : Array (Option Stored)) (older : Option Nat) : IO (Option Stored) := do
  let mut edges := []
  for h : d in [0:children.size] do
    if let some child := children[d] then edges := (← log.putAtom (branchAtom d), child) :: edges
  if edges.isEmpty then return none
  return some (← log.putNode edges older)

/-- This defines the tree for some entries, starting at one depth. Updates must give the same tree. -/
partial def build (log : Log) (entries : Array Entry) (depth := 0) (older : Option Nat := none) :
    IO (Option Stored) := do
  if entries.isEmpty then return none
  if entries.size ≤ maxLeaf then
    return some (← log.putNode (entries.toList.map fun e => (e.edge, e.child)) older)
  if depth ≥ 64 then throw (IO.userError "two different keys have the same hash")
  let mut groups := Array.replicate 16 #[]
  for e in entries do groups := groups.modify (digit e.key depth) (·.push e)
  putBranch log (← groups.mapM fun group => build log group (depth + 1)) older

/-- Every entry, in no particular order. With a limit, this can stop early once it is passed. -/
partial def entries (log : Log) (root : Option Stored) (limit : Option Nat := none) : IO (Array Entry) := do
  let some root := root | return #[]
  let node ← log.node (← offset root)
  match ← branches? log node.edges with
  | none => node.edges.toArray.mapM (entryOf log)
  | some children =>
    let mut result := #[]
    for child in children do
      if limit.any (result.size > ·) then break
      if child.isSome then result := result ++ (← entries log child limit)
    return result

partial def find? (log : Log) (root : Option Stored) (key : Hash) (depth := 0) : IO (Option Entry) := do
  let some root := root | return none
  let node ← log.node (← offset root)
  match ← branches? log node.edges with
  | none => return (← node.edges.toArray.mapM (entryOf log)).find? (·.key == key)
  | some children => find? log children[digit key depth]! key (depth + 1)

/-- Remove keys, then add entries. An added entry replaces one with the same key. Changed nodes can fall
back to the node they replace. -/
partial def update (log : Log) (root : Option Stored) (remove : Array Hash) (add : Array Entry) (depth := 0) :
    IO (Option Stored) := do
  if remove.isEmpty && add.isEmpty then return root
  let some old := root | build log add depth
  let at' ← offset old
  match ← branches? log (← log.node at').edges with
  | none =>
    let gone := Std.HashSet.ofArray (remove ++ add.map Entry.key)
    let kept := (← entries log root).filter (!gone.contains ·.key)
    build log (kept ++ add) depth (some at')
  | some children =>
    let mut removes := Array.replicate 16 #[]
    let mut adds := Array.replicate 16 #[]
    for key in remove do removes := removes.modify (digit key depth) (·.push key)
    for e in add do adds := adds.modify (digit e.key depth) (·.push e)
    let mut next := children
    for d in [0:16] do
      next := next.set! d (← update log children[d]! removes[d]! adds[d]! (depth + 1))
    -- If few enough entries are left, they must become a leaf, as `build` would have made.
    unless remove.isEmpty do
      let mut rest := #[]
      for child in next do
        if rest.size ≤ maxLeaf then rest := rest ++ (← entries log child (some maxLeaf))
      if rest.size ≤ maxLeaf then return ← build log rest depth (some at')
    putBranch log next (some at')

end PuddingDB.Tree
