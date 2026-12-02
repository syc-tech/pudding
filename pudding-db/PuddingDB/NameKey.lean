/-! Keys made from names. A pointer's key is its name's bytes, two base-16 digits each, most significant
first, padded with zeros. So keys are in the same order as names, and the pointers whose names share a
prefix are exactly those whose keys share the prefix's digits.

The digits are numbered from the bottom: digit `k` of a number is `n / 16 ^ k % 16`. -/

namespace PuddingDB.NameKey

/-- Digit `k` of a number, counted from the least significant. -/
def digit (k n : Nat) : Nat := n / 16 ^ k % 16

/-- The number with these digits, most significant first. -/
def ofDigits (ds : List Nat) : Nat := ds.foldl (fun a d => a * 16 + d) 0

/-- The number with these digits, least significant first. -/
def ofDigitsLE : List Nat → Nat
  | [] => 0
  | d :: ds => d + 16 * ofDigitsLE ds

/-- A byte's two digits, the high one first. -/
def byteDigits (b : UInt8) : List Nat := [b.toNat / 16, b.toNat % 16]

/-- A name's digits: two for each byte of its UTF-8 encoding. -/
def nameDigits (name : String) : List Nat := name.toUTF8.toList.flatMap byteDigits

/-- A name's key in a tree whose keys have `width` digits: its digits, then zeros. -/
def key (width : Nat) (name : String) : Nat :=
  let ds := nameDigits name
  ofDigits (ds ++ List.replicate (width - ds.length) 0)

/-! ### Digits of a number -/

theorem foldl_digits (a : Nat) (ds : List Nat) :
    ds.foldl (fun a d => a * 16 + d) a = a * 16 ^ ds.length + ds.foldl (fun a d => a * 16 + d) 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 16 + d), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 16 (16 ^ ds.length)]

theorem ofDigits_cons (d : Nat) (ds : List Nat) : ofDigits (d :: ds) = d * 16 ^ ds.length + ofDigits ds := by
  unfold ofDigits
  rw [List.foldl_cons, foldl_digits]
  simp

theorem ofDigits_append_single (ds : List Nat) (d : Nat) : ofDigits (ds ++ [d]) = ofDigits ds * 16 + d := by
  simp [ofDigits, List.foldl_append]

theorem ofDigitsLE_append_single (ds : List Nat) (d : Nat) :
    ofDigitsLE (ds ++ [d]) = ofDigitsLE ds + d * 16 ^ ds.length := by
  induction ds with
  | nil => simp [ofDigitsLE]
  | cons x ds ih =>
    simp only [List.cons_append, ofDigitsLE, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (16 ^ ds.length) 16, ← Nat.mul_assoc d, Nat.mul_comm d 16, Nat.mul_assoc]
    omega

theorem ofDigits_reverse (ds : List Nat) : ofDigits ds = ofDigitsLE ds.reverse := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [ofDigits_cons, List.reverse_cons, ofDigitsLE_append_single, ih, List.length_reverse]
    omega

theorem ofDigitsLE_lt {ds : List Nat} (small : ∀ d ∈ ds, d < 16) : ofDigitsLE ds < 16 ^ ds.length := by
  induction ds with
  | nil => simp [ofDigitsLE]
  | cons d ds ih =>
    have hd := small d (by simp)
    have rest := ih fun x hx => small x (by simp [hx])
    simp only [ofDigitsLE, List.length_cons, Nat.pow_succ]
    have : 16 * ofDigitsLE ds + 16 ≤ 16 * 16 ^ ds.length := by
      have := Nat.mul_le_mul_left 16 (Nat.succ_le_of_lt rest)
      omega
    omega

theorem digit_ofDigitsLE {ds : List Nat} (small : ∀ d ∈ ds, d < 16) {k : Nat} (h : k < ds.length) :
    digit k (ofDigitsLE ds) = ds[k] := by
  induction ds generalizing k with
  | nil => simp at h
  | cons d ds ih =>
    have hd := small d (by simp)
    cases k with
    | zero =>
      simp only [digit, Nat.pow_zero, Nat.div_one, ofDigitsLE, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      have rest := ih (fun x hx => small x (by simp [hx])) h
      simp only [List.getElem_cons_succ, ← rest, digit, ofDigitsLE, Nat.pow_succ]
      rw [Nat.mul_comm (16 ^ k) 16, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

/-- Digit `k` from the top of a number with these digits, most significant first, is the `k`th digit. -/
theorem digit_ofDigits {ds : List Nat} (small : ∀ d ∈ ds, d < 16) {i : Nat} (h : i < ds.length) :
    digit (ds.length - 1 - i) (ofDigits ds) = ds[i] := by
  rw [ofDigits_reverse, digit_ofDigitsLE (fun d hd => small d (List.mem_reverse.mp hd)) (by simp; omega),
    List.getElem_reverse]
  congr 1
  omega

/-! ### Prefixes -/

/-- Whether a number's top digits, below `level`, are these. -/
def prefixed : Nat → List Nat → Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | below + 1, d :: ds, n => digit below n == d && prefixed below ds n

/-- A number with `ds` as its digits starts, at position `i` from the top, with `ps` exactly when `ps` is
what `ds` has there. -/
theorem prefixed_ofDigits {ds : List Nat} (small : ∀ d ∈ ds, d < 16) :
    ∀ (ps : List Nat) (i : Nat), i ≤ ds.length →
      (prefixed (ds.length - i) ps (ofDigits ds) = true ↔ ps <+: ds.drop i)
  | [], _, _ => by simp [prefixed]
  | p :: ps, i, hi => by
    by_cases end_ : i = ds.length
    · subst end_
      simp [prefixed]
    · have lt : i < ds.length := by omega
      obtain ⟨below, hb⟩ : ∃ below, ds.length - i = below + 1 := ⟨ds.length - i - 1, by omega⟩
      rw [hb]
      simp only [prefixed, Bool.and_eq_true, beq_iff_eq]
      have digitEq : digit below (ofDigits ds) = ds[i] := by
        have := digit_ofDigits small lt
        rwa [show ds.length - 1 - i = below by omega] at this
      have rest := prefixed_ofDigits small ps (i + 1) (by omega)
      rw [show ds.length - (i + 1) = below by omega] at rest
      rw [digitEq, rest, List.drop_eq_getElem_cons lt, List.cons_prefix_cons]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-! ### Names -/

theorem byteDigits_small (b : UInt8) : ∀ d ∈ byteDigits b, d < 16 := by
  have : b.toNat < 256 := b.toNat_lt
  simp only [byteDigits, List.mem_cons, List.not_mem_nil, or_false]
  rintro d (rfl | rfl) <;> omega

theorem byteDigits_inj {a b : UInt8} (h : byteDigits a = byteDigits b) : a = b := by
  simp only [byteDigits, List.cons.injEq, and_true] at h
  have : a.toNat = b.toNat := by have := Nat.div_add_mod a.toNat 16; have := Nat.div_add_mod b.toNat 16; omega
  exact UInt8.toNat_inj.mp this

theorem nameDigits_small (name : String) : ∀ d ∈ nameDigits name, d < 16 := by
  intro d hd
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hd
  exact byteDigits_small b d hb

theorem nameDigits_length (name : String) : (nameDigits name).length = 2 * name.toUTF8.toList.length := by
  unfold nameDigits
  generalize name.toUTF8.toList = bytes
  induction bytes with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.length_append, ih, byteDigits, List.length_cons, List.length_nil]; omega

/-- Encoded bytes start with encoded bytes exactly when the bytes start with them, if the prefix has no
zero byte, which is what the padding is made of. -/
theorem flatMap_prefix :
    ∀ (a b : List UInt8) (pad : Nat), (∀ x ∈ a, x ≠ 0) →
      (a.flatMap byteDigits <+: b.flatMap byteDigits ++ List.replicate pad 0 ↔ a <+: b)
  | [], _, _, _ => by simp
  | x :: a, [], pad, nz => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.prefix_nil, List.cons_ne_nil,
      iff_false, byteDigits]
    rintro ⟨t, ht⟩
    have hx : x ≠ 0 := nz x (by simp)
    have zero : ∀ d, d ∈ [x.toNat / 16, x.toNat % 16] → d = 0 := fun d hd =>
      List.eq_of_mem_replicate (ht ▸ List.mem_append_left _ (List.mem_append_left _ hd))
    have hi := zero (x.toNat / 16) (by simp)
    have lo := zero (x.toNat % 16) (by simp)
    apply hx
    apply UInt8.toNat_inj.mp
    have := Nat.div_add_mod x.toNat 16
    simp only [UInt8.toNat_zero]
    omega
  | x :: a, y :: b, pad, nz => by
    simp only [List.flatMap_cons, byteDigits, List.cons_append, List.nil_append,
      List.cons_prefix_cons]
    rw [flatMap_prefix a b pad fun z hz => nz z (by simp [hz])]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨byteDigits_inj (by simp [byteDigits, h1, h2]), h3⟩
    · rintro ⟨rfl, h3⟩
      exact ⟨rfl, rfl, h3⟩

/-- In a tree of keys `width` digits wide, a name's key starts with a prefix's digits exactly when the
name starts with the prefix. Neither may be too long, and the prefix may not hold a zero byte. -/
theorem prefixed_key {width : Nat} {name pre : String} (fits : (nameDigits name).length ≤ width)
    (nz : ∀ x ∈ pre.toUTF8.toList, x ≠ 0) :
    prefixed width (nameDigits pre) (key width name) = true ↔ pre.toUTF8.toList <+: name.toUTF8.toList := by
  have small : ∀ d ∈ nameDigits name ++ List.replicate (width - (nameDigits name).length) 0, d < 16 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact nameDigits_small name d hd
    · rw [List.eq_of_mem_replicate hd]; decide
  have len : (nameDigits name ++ List.replicate (width - (nameDigits name).length) 0).length = width := by
    simp; omega
  have := prefixed_ofDigits small (nameDigits pre) 0 (Nat.zero_le _)
  rw [len, Nat.sub_zero, List.drop_zero] at this
  unfold key
  rw [this]
  exact flatMap_prefix _ _ _ nz

end PuddingDB.NameKey
