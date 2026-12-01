/-! Reversible edits to an ordered list, with a proof that undoing an edit restores the original list. -/

namespace PuddingDB.Reverse

/-- What splitting means: the items to keep, and each removed item with its original position. -/
def splitSpec (gone : α → Bool) : List α → Nat → List α × List (Nat × α)
  | [], _ => ([], [])
  | x :: xs, i =>
    let rest := splitSpec gone xs (i + 1)
    if gone x then (rest.1, (i, x) :: rest.2) else (x :: rest.1, rest.2)

/-- The tail-recursive version, for long lists. -/
def splitFrom (gone : α → Bool) : List α → Nat → List α → List (Nat × α) → List α × List (Nat × α)
  | [], _, kept, removed => (kept.reverse, removed.reverse)
  | x :: xs, i, kept, removed =>
    if gone x then splitFrom gone xs (i + 1) kept ((i, x) :: removed)
    else splitFrom gone xs (i + 1) (x :: kept) removed

theorem splitFrom_eq (gone : α → Bool) (xs : List α) (i : Nat) (kept : List α) (removed : List (Nat × α)) :
    splitFrom gone xs i kept removed =
      (kept.reverse ++ (splitSpec gone xs i).1, removed.reverse ++ (splitSpec gone xs i).2) := by
  induction xs generalizing i kept removed with
  | nil => simp [splitFrom, splitSpec]
  | cons x xs ih =>
    simp only [splitFrom, splitSpec]
    split <;> simp [ih]

def split (gone : α → Bool) (xs : List α) : List α × List (Nat × α) := splitFrom gone xs 0 [] []

/-- Put removed items back at their original positions. -/
def rebuild : List α → List (Nat × α) → Nat → List α → List α
  | kept, [], _, acc => acc.reverse ++ kept
  | [], (_, v) :: removed, i, acc => rebuild [] removed (i + 1) (v :: acc)
  | x :: kept, (p, v) :: removed, i, acc =>
    if p = i then rebuild (x :: kept) removed (i + 1) (v :: acc)
    else rebuild kept ((p, v) :: removed) (i + 1) (x :: acc)
termination_by kept removed => kept.length + removed.length

theorem splitSpec_positions (gone : α → Bool) (xs : List α) (i : Nat) :
    ∀ r ∈ (splitSpec gone xs i).2, i ≤ r.1 := by
  induction xs generalizing i with
  | nil => simp [splitSpec]
  | cons x xs ih =>
    intro r hr
    simp only [splitSpec] at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (i + 1) r hr)
    · exact Nat.le_of_succ_le (ih (i + 1) r hr)

theorem rebuild_removed (kept : List α) (v : α) (removed : List (Nat × α)) (i : Nat) (acc : List α) :
    rebuild kept ((i, v) :: removed) i acc = rebuild kept removed (i + 1) (v :: acc) := by
  cases kept <;> simp [rebuild]

theorem rebuild_kept (x : α) (kept : List α) (removed : List (Nat × α)) (i : Nat) (acc : List α)
    (later : ∀ r ∈ removed, i + 1 ≤ r.1) :
    rebuild (x :: kept) removed i acc = rebuild kept removed (i + 1) (x :: acc) := by
  cases removed with
  | nil => simp [rebuild]
  | cons r removed =>
    obtain ⟨p, v⟩ := r
    have : i + 1 ≤ p := later (p, v) (by simp)
    have : p ≠ i := by omega
    simp [rebuild, this]

theorem rebuild_splitSpec (gone : α → Bool) (xs : List α) (i : Nat) (acc : List α) :
    rebuild (splitSpec gone xs i).1 (splitSpec gone xs i).2 i acc = acc.reverse ++ xs := by
  induction xs generalizing i acc with
  | nil => simp [splitSpec, rebuild]
  | cons x xs ih =>
    simp only [splitSpec]
    split
    · simp only [rebuild_removed]
      simpa using ih (i + 1) (x :: acc)
    · simp only
      rw [rebuild_kept _ _ _ _ _ (splitSpec_positions gone xs (i + 1))]
      simpa using ih (i + 1) (x :: acc)

/-- Remove items, then add new ones at the end. Also returns what is needed to undo this. -/
def edit (gone : α → Bool) (add xs : List α) : List α × List (Nat × α) :=
  let (kept, removed) := split gone xs
  (kept ++ add, removed)

/-- Drop the added items, then put the removed ones back. -/
def undo (added : Nat) (removed : List (Nat × α)) (ys : List α) : List α :=
  rebuild (ys.take (ys.length - added)) removed 0 []

/-- Undoing an edit restores the original list exactly, including its order. -/
theorem undo_edit (gone : α → Bool) (add xs : List α) :
    undo add.length (edit gone add xs).2 (edit gone add xs).1 = xs := by
  simp [undo, edit, split, splitFrom_eq, rebuild_splitSpec]

end PuddingDB.Reverse
