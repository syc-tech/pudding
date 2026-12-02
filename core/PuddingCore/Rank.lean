/-! Positions among siblings. A rank is a list of numbers, compared like words in a dictionary. Two people
can add rows under the same parent at once, because each new row only needs a rank of its own. -/

namespace Pudding.Rank

/-- A rank that does not end in zero, so there is always room before it. -/
def Good : List Nat → Prop
  | [] => False
  | [x] => x ≠ 0
  | _ :: xs => Good xs

/-- A rank after `lo` and before `hi`. An empty `lo` means the start, and `none` means the end. -/
def between : List Nat → Option (List Nat) → List Nat
  | [], none => [1]
  | x :: _, none => [x + 1]
  | [], some [] => [1]
  | [], some (y :: ys) => if 1 < y then [1] else if y = 1 then [0, 1] else 0 :: between [] (some ys)
  | x :: _, some [] => [x + 1]
  | x :: xs, some (y :: ys) =>
    if x = y then x :: between xs (some ys)
    else if x + 1 < y then [x + 1]
    else x :: between xs none

theorem good_cons {x : Nat} {xs : List Nat} (h : Good xs) : Good (x :: xs) := by
  cases xs with
  | nil => exact absurd h id
  | cons => exact h

theorem good_cons_tail {x y : Nat} {ys : List Nat} (h : Good (x :: y :: ys)) : Good (y :: ys) := h

/-- A rank placed at the end comes after `lo`. -/
theorem between_none (lo : List Nat) : lo < between lo none ∧ Good (between lo none) := by
  cases lo with
  | nil => exact ⟨by simp [between], by simp [between, Good]⟩
  | cons x xs =>
    simp only [between]
    exact ⟨List.cons_lt_cons_iff.mpr (.inl (Nat.lt_succ_self x)), by simp [Good]⟩

private theorem lt_of_head_lt {x y : Nat} {xs ys : List Nat} (h : x < y) : x :: xs < y :: ys :=
  List.cons_lt_cons_iff.mpr (.inl h)

private theorem cons_lt_cons_same {x : Nat} {xs ys : List Nat} (h : xs < ys) : x :: xs < x :: ys :=
  List.cons_lt_cons_iff.mpr (.inr ⟨rfl, h⟩)

/-- A rank placed before `hi` comes after the start and before `hi`. -/
theorem between_nil (hi : List Nat) (good : Good hi) :
    [] < between [] (some hi) ∧ between [] (some hi) < hi ∧ Good (between [] (some hi)) := by
  induction hi with
  | nil => exact absurd good id
  | cons y ys ih =>
    simp only [between]
    by_cases big : 1 < y
    · simp only [big, ↓reduceIte]
      exact ⟨(List.nil_lt_cons _ _), lt_of_head_lt big, by simp [Good]⟩
    · by_cases one : y = 1
      · subst one
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact ⟨(List.nil_lt_cons _ _), lt_of_head_lt (by decide), by simp [Good]⟩
      · have zero : y = 0 := by omega
        subst zero
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_ne_one]
        cases ys with
        | nil => exact absurd good (by simp [Good])
        | cons z zs =>
          obtain ⟨-, lt, g⟩ := ih (good_cons_tail good)
          exact ⟨(List.nil_lt_cons _ _), cons_lt_cons_same lt, good_cons g⟩

/-- A rank placed between two ranks comes strictly between them, and leaves room before it. -/
theorem between_some (lo hi : List Nat) (lt : lo < hi) (good : Good hi) :
    lo < between lo (some hi) ∧ between lo (some hi) < hi ∧ Good (between lo (some hi)) := by
  induction lo generalizing hi with
  | nil => exact between_nil hi good
  | cons x xs ih =>
    cases hi with
    | nil => exact absurd lt (List.not_lt_nil _)
    | cons y ys =>
      simp only [between]
      by_cases same : x = y
      · subst same
        simp only [↓reduceIte]
        have lt' : xs < ys := by
          rcases List.cons_lt_cons_iff.mp lt with h | ⟨-, h⟩
          · exact absurd h (Nat.lt_irrefl x)
          · exact h
        have good' : Good ys := by
          cases ys with
          | nil => exact absurd lt' (List.not_lt_nil _)
          | cons => exact good_cons_tail good
        obtain ⟨a, b, c⟩ := ih ys lt' good'
        exact ⟨cons_lt_cons_same a, cons_lt_cons_same b, good_cons c⟩
      · have xy : x < y := by
          rcases List.cons_lt_cons_iff.mp lt with h | ⟨h, -⟩
          · exact h
          · exact absurd h same
        simp only [same, ↓reduceIte]
        by_cases gap : x + 1 < y
        · simp only [gap, ↓reduceIte]
          exact ⟨lt_of_head_lt (Nat.lt_succ_self x), lt_of_head_lt gap, by simp [Good]⟩
        · simp only [gap, ↓reduceIte]
          obtain ⟨a, c⟩ := between_none xs
          exact ⟨cons_lt_cons_same a, lt_of_head_lt xy, good_cons c⟩

end Pudding.Rank
