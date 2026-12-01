import Std.Data.HashMap

/-! Items grouped by key, with proofs that no item is lost. -/

namespace PuddingDB

/-- Each group stores its size, so a search can choose the smallest. The sizes need not be trusted. -/
abbrev Groups (κ α : Type) [BEq κ] [Hashable κ] := Std.HashMap κ (Nat × List α)

namespace Groups
variable {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

def group (groups : Groups κ α) (k : κ) : Nat × List α := groups.getD k (0, [])

def add (x : α) : List κ → Groups κ α → Groups κ α
  | [], groups => groups
  | k :: ks, groups =>
    let (n, xs) := group groups k
    add x ks (groups.insert k (n + 1, x :: xs))

theorem add_spec (x : α) (ks : List κ) (groups : Groups κ α) :
    (∀ k y, y ∈ (group groups k).2 → y ∈ (group (add x ks groups) k).2) ∧
    (∀ k ∈ ks, x ∈ (group (add x ks groups) k).2) := by
  induction ks generalizing groups with
  | nil => exact ⟨fun _ _ h => h, by simp⟩
  | cons k ks ih =>
    simp only [add]
    obtain ⟨keep, added⟩ := ih (groups.insert k ((group groups k).1 + 1, x :: (group groups k).2))
    refine ⟨fun k' y hy => keep k' y ?_, fun k' hk' => ?_⟩
    · simp only [group, Std.HashMap.getD_insert] at hy ⊢
      split
      · rename_i eq
        have eq : k = k' := by simpa using eq
        subst eq
        exact List.mem_cons_of_mem _ hy
      · exact hy
    · rcases List.mem_cons.mp hk' with rfl | hk'
      · apply keep
        simp [group]
      · exact added k' hk'

def smallest (groups : Groups κ α) : List κ → Nat × List α → Nat × List α
  | [], best => best
  | k :: ks, best =>
    let next := group groups k
    smallest groups ks (if next.1 < best.1 then next else best)

omit [LawfulBEq κ] in
theorem mem_smallest {groups : Groups κ α} {x : α} (ks : List κ) (best : Nat × List α)
    (hb : x ∈ best.2) (hk : ∀ k ∈ ks, x ∈ (group groups k).2) : x ∈ (smallest groups ks best).2 := by
  induction ks generalizing best with
  | nil => exact hb
  | cons k ks ih =>
    simp only [smallest]
    apply ih
    · split
      · exact hk k (by simp)
      · exact hb
    · exact fun k' h => hk k' (by simp [h])

end Groups
end PuddingDB
