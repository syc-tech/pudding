import PuddingDB.Reverse
import Std.Data.HashSet

/-! Storing a list as its differences from an older one. Anything not mentioned falls back to the older
list. This only affects storage, never hashes. -/

namespace PuddingDB.Fallback

/-- Positions dropped from the older list, then items added at positions in the newer list. -/
structure Delta (α : Type) where
  removed : List Nat
  added : List (Nat × α)
  deriving Repr, Inhabited

def dropAt : List Nat → Nat → List α → List α → List α
  | _, _, [], acc => acc.reverse
  | [], _, xs, acc => acc.reverse ++ xs
  | r :: rs, i, x :: xs, acc =>
    if r = i then dropAt rs (i + 1) xs acc else dropAt (r :: rs) (i + 1) xs (x :: acc)

def Delta.apply (d : Delta α) (older : List α) : List α :=
  Reverse.rebuild (dropAt d.removed 0 older []) d.added 0 []

/-- Find the differences. Return them only if they rebuild the newer list exactly. -/
def Delta.make? [DecidableEq α] [Hashable α] (older newer : List α) : Option (Delta α) :=
  let old := Std.HashSet.ofList older
  let new := Std.HashSet.ofList newer
  let removed := (Reverse.split (!new.contains ·) older).2.map Prod.fst
  let d : Delta α := ⟨removed, (Reverse.split (!old.contains ·) newer).2⟩
  if d.apply older = newer then some d else none

/-- A stored difference always rebuilds exactly the list it stands for. -/
theorem Delta.make?_exact [DecidableEq α] [Hashable α] {older newer : List α} {d : Delta α}
    (h : Delta.make? older newer = some d) : d.apply older = newer := by
  simp only [Delta.make?] at h
  split at h
  · rename_i exact
    cases h
    exact exact
  · contradiction

end PuddingDB.Fallback
