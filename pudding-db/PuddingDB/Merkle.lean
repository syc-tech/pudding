import Leancrypto.Sha2

/-! The identity of triples. A node's hash covers its sorted `(edge hash, child hash)` pairs, so a triple
means `(parent hash, edge hash, child hash)`. -/

namespace PuddingDB.Merkle

/-- A SHA-256 digest, as a number. -/
abbrev Hash := Nat
abbrev Pair := Nat × Nat

def pairLe (a b : Pair) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

def canonical (pairs : List Pair) : List Pair := pairs.mergeSort pairLe

/-- Edge order cannot affect the canonical form. -/
theorem canonical_perm {a b : List Pair} (h : a.Perm b) : canonical a = canonical b := by
  have sorted : ∀ l : List Pair, (canonical l).Pairwise (fun x y => pairLe x y = true) := fun l =>
    List.pairwise_mergeSort
      (by intro x y z hxy hyz; simp only [pairLe, decide_eq_true_eq] at *; omega)
      (by intro x y; simp only [pairLe, Bool.or_eq_true, decide_eq_true_eq]; omega) l
  refine List.Perm.eq_of_pairwise ?_ (sorted a) (sorted b)
    ((List.mergeSort_perm a _).trans (h.trans (List.mergeSort_perm b _).symm))
  intro x y _ _ hxy hyx
  simp only [pairLe, decide_eq_true_eq] at hxy hyx
  exact Prod.ext (by omega) (by omega)

/-- What an atom is used for. Different kinds never share a hash input, so no text is reserved. -/
inductive Kind where
  | str | int | ctor | seq
  | head | arg | item
  | member | pointer | branch
  | members | pointers | info
  deriving DecidableEq, Hashable, Inhabited, Repr

def Kind.all : List Kind :=
  [.str, .int, .ctor, .seq, .head, .arg, .item, .member, .pointer, .branch, .members, .pointers, .info]

def Kind.toByte (k : Kind) : UInt8 := (Kind.all.idxOf k).toUInt8
def Kind.ofByte? (b : UInt8) : Option Kind := Kind.all[b.toNat]?

theorem Kind.ofByte?_toByte (k : Kind) : Kind.ofByte? k.toByte = some k := by cases k <;> decide

/-- A node with no edges: a literal, a constructor name or an edge name. -/
structure Atom where
  kind : Kind
  text : String := ""
  deriving DecidableEq, Hashable, Inhabited, Repr

def putWord (out : ByteArray) (w : UInt64) : ByteArray :=
  let byte := fun (shift : UInt64) => (w >>> shift).toUInt8
  ((((((((out.push (byte 56)).push (byte 48)).push (byte 40)).push (byte 32)).push (byte 24)).push (byte 16)).push
    (byte 8)).push (byte 0))

def getWord (bytes : ByteArray) (start : Nat) : UInt64 :=
  let byte := fun (i : Nat) (scale : UInt64) => (bytes.get! (start + i)).toUInt64 * scale
  byte 0 0x100000000000000 + byte 1 0x1000000000000 + byte 2 0x10000000000 + byte 3 0x100000000 +
    byte 4 0x1000000 + byte 5 0x10000 + byte 6 0x100 + byte 7 1

def putHash (out : ByteArray) (h : Hash) : ByteArray :=
  putWord (putWord (putWord (putWord out (h >>> 192).toUInt64) (h >>> 128).toUInt64) (h >>> 64).toUInt64) h.toUInt64

def getHash (bytes : ByteArray) (start : Nat) : Hash :=
  let word := fun (i : Nat) => (getWord bytes (start + 8 * i)).toNat
  (word 0 <<< 192) + (word 1 <<< 128) + (word 2 <<< 64) + word 3

def sha256 (bytes : ByteArray) : Hash := getHash (Leancrypto.Sha256.hash bytes) 0

/-- The first byte keeps atoms and nodes apart. -/
def atomHash (a : Atom) : Hash := sha256 (ByteArray.mk #[0x61, a.kind.toByte] ++ a.text.toUTF8)

def nodeHash (pairs : List Pair) : Hash :=
  sha256 ((canonical pairs).foldl (fun out p => putHash (putHash out p.1) p.2) (ByteArray.mk #[0x6e]))

/-- The order in which a node's triples are listed cannot affect its hash. -/
theorem nodeHash_perm {a b : List Pair} (h : a.Perm b) : nodeHash a = nodeHash b := by
  simp only [nodeHash, canonical_perm h]

end PuddingDB.Merkle
