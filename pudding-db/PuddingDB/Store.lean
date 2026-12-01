import PuddingDB.Merkle

/-! What values and hash trees need from storage. They are written once, for any implementation. The log
implements these operations with a file, and `Model` implements them with a pure function for proofs. -/

namespace PuddingDB.Log
open Merkle

/-- How a triple refers to an edge or child on disk. Short atoms are written in place. -/
inductive Link where
  | at (offset : Nat)
  | atom (atom : Atom)
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Edge := Link × Link

/-- An identity, and where it is stored. -/
structure Stored where
  link : Link
  hash : Hash
  deriving DecidableEq, Inhabited

def maxInline := 24

/-- A node's hash, and its links in the order of their hashes. -/
def nodeOf (edges : List (Stored × Stored)) : Hash × List Edge :=
  let sorted := edges.mergeSort fun a b => pairLe (a.1.hash, a.2.hash) (b.1.hash, b.2.hash)
  (nodeHash (sorted.map fun (e, c) => (e.hash, c.hash)), sorted.map fun (e, c) => (e.link, c.link))

structure Store (m : Type → Type) where
  fail : {α : Type} → String → m α
  /-- A link's atom, or `none` if it refers to a node. -/
  atom? : Link → m (Option Atom)
  /-- A node's triples, after any fallbacks. -/
  node : Nat → m (List Edge)
  hash : Link → m Hash
  /-- The same as `Merkle.atomHash`, which the log caches. -/
  atomHash : Atom → m Hash
  putAtom : Atom → m Stored
  /-- The second argument can suggest a node to fall back to. It must not affect the result's meaning. -/
  putNode : List (Stored × Stored) → Option Nat → m Stored

variable {m : Type → Type} [Monad m]

@[inline] def Store.stored (store : Store m) (link : Link) : m Stored := do return ⟨link, ← store.hash link⟩

end PuddingDB.Log
