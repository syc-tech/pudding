import Std.Data.HashMap

/-! Text that several people edit at once. Each character has an id that is never reused, and is placed
after the character it was typed after. Deleting a character only marks it. The text is computed from the
set of edits alone, so everyone who has the same edits sees the same text, whatever order they arrived in.
This is the replicated growable array (RGA) of Roh et al., 2011. -/

namespace Pudding.Text

/-- A character's id. Each editor counts its own edits, and starts above every count it has seen. -/
structure Id where
  clock : Nat
  site : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

instance : LT Id := ⟨fun a b => a.clock < b.clock ∨ (a.clock = b.clock ∧ a.site < b.site)⟩

instance (a b : Id) : Decidable (a < b) := by unfold LT.lt instLTId; exact inferInstance

inductive Edit where
  /-- Type `char` right after `after`, or at the start. -/
  | insert (id : Id) (after : Option Id) (char : Char)
  | delete (id : Id)
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Insert where
  id : Id
  after : Option Id
  char : Char
  deriving DecidableEq, Repr, Inhabited

/-- Every field of an insert as numbers, so that inserts can be put in one order. -/
def Insert.key (i : Insert) : List Nat :=
  [i.id.clock, i.id.site, i.char.toNat] ++ match i.after with
    | none => [0]
    | some x => [1, x.clock, x.site]

def Insert.le (a b : Insert) : Bool := decide (a.key ≤ b.key)

def inserts (edits : List Edit) : List Insert :=
  edits.filterMap fun | .insert id after c => some ⟨id, after, c⟩ | .delete _ => none

def deleted (edits : List Edit) : List Id :=
  edits.filterMap fun | .delete id => some id | .insert .. => none

/-- The inserts in one order that depends only on which inserts there are. -/
def canonical (edits : List Edit) : List Insert :=
  ((inserts edits).eraseDups).mergeSort Insert.le

/-- Characters typed after the same character, newest first, so a new character goes right after what it
was typed after. -/
def newestFirst (a b : Insert) : Bool := decide (b.id < a.id) || a.id == b.id

/-- Walk the characters in order: each character, then what was typed after it. `fuel` bounds the walk. -/
def walk (children : Option Id → List Insert) : Nat → Option Id → List Insert
  | 0, _ => []
  | fuel + 1, parent => (children parent).flatMap fun i => i :: walk children fuel (some i.id)

/-- Every character in order, with its id, including deleted ones. -/
def characters (edits : List Edit) : List Insert :=
  let all := canonical edits
  let groups : Std.HashMap (Option Id) (Array Insert) :=
    all.foldl (fun m i => m.alter i.after fun xs => some ((xs.getD #[]).push i)) {}
  walk (fun p => ((groups.getD p #[]).toList.mergeSort newestFirst)) (all.length + 1) none

/-- The text everyone sees: the characters in order, without deleted ones. -/
def visible (edits : List Edit) : List (Id × Char) :=
  let gone := deleted edits
  (characters edits).filterMap fun i => if gone.contains i.id then none else some (i.id, i.char)

def text (edits : List Edit) : String := String.ofList ((visible edits).map (·.2))

/-! ### Editing -/

def clockOf : Edit → Nat
  | .insert id .. | .delete id => id.clock

/-- A count above every edit seen so far. -/
def nextClock (edits : List Edit) : Nat := edits.foldl (fun m e => max m (clockOf e)) 0 + 1

/-- Type `s` at a position in the visible text. Each character follows the one before it. -/
def typeAt (edits : List Edit) (site index : Nat) (s : String) : List Edit :=
  let shown := visible edits
  let start := if index == 0 then none else (shown[index - 1]?).map (·.1)
  let clock := nextClock edits
  let (_, out) := s.toList.foldl (init := (start, #[])) fun (after, out) c =>
    let id : Id := ⟨clock + out.size, site⟩
    (some id, out.push (.insert id after c))
  out.toList

/-- Delete `count` visible characters from a position. -/
def deleteAt (edits : List Edit) (index count : Nat) : List Edit :=
  (((visible edits).drop index).take count).map fun (id, _) => .delete id

/-- The edits for a stored text. Everyone who loads the same text gets the same ids. -/
def ofString (s : String) : List Edit := typeAt [] 0 0 s

/-! ### Everyone who has the same edits sees the same text -/

private theorem key_inj {a b : Insert} (h : a.key = b.key) : a = b := by
  obtain ⟨⟨c1, s1⟩, a1, ch1⟩ := a
  obtain ⟨⟨c2, s2⟩, a2, ch2⟩ := b
  have char : ∀ x y : Char, x.toNat = y.toNat → x = y := fun x y h => Char.ext (UInt32.toNat_inj.mp h)
  rcases a1 with _ | ⟨x1, y1⟩ <;> rcases a2 with _ | ⟨x2, y2⟩ <;> simp [Insert.key] at h
  · obtain ⟨rfl, rfl, h⟩ := h; rw [char _ _ h]
  · obtain ⟨rfl, rfl, h, rfl, rfl⟩ := h; rw [char _ _ h]

private theorem le_total (a b : Insert) : (Insert.le a b || Insert.le b a) = true := by
  simpa [Insert.le] using List.le_total a.key b.key

private theorem le_trans (a b c : Insert) (h1 : Insert.le a b = true) (h2 : Insert.le b c = true) :
    Insert.le a c = true := by
  simp only [Insert.le, decide_eq_true_eq] at *
  exact List.le_trans h1 h2

private theorem nodup_eraseDups [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, ih _ (by subst h; exact Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl⟩
      simp [List.mem_eraseDups]

/-- Two lists of edits with the same members give the same inserts, in the same order. -/
theorem canonical_eq {e₁ e₂ : List Edit} (same : ∀ e, e ∈ e₁ ↔ e ∈ e₂) : canonical e₁ = canonical e₂ := by
  have mem : ∀ i, i ∈ inserts e₁ ↔ i ∈ inserts e₂ := by
    intro i; simp only [inserts, List.mem_filterMap]
    constructor <;> (rintro ⟨e, he, h⟩; exact ⟨e, by simpa [same] using he, h⟩)
  have perm : (inserts e₁).eraseDups.Perm (inserts e₂).eraseDups :=
    (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr
      fun i => by simp [List.mem_eraseDups, mem]
  apply List.Perm.eq_of_pairwise (le := fun a b => Insert.le a b = true)
  · intro a b _ _ h1 h2
    simp only [Insert.le, decide_eq_true_eq] at h1 h2
    exact key_inj (List.le_antisymm h1 h2)
  · exact List.pairwise_mergeSort le_trans le_total _
  · exact List.pairwise_mergeSort le_trans le_total _
  · exact (List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm)

/-- Whatever order edits arrive in, and however often, everyone with the same edits sees the same text. -/
theorem text_eq {e₁ e₂ : List Edit} (same : ∀ e, e ∈ e₁ ↔ e ∈ e₂) : text e₁ = text e₂ := by
  have deletes : ∀ i, i ∈ deleted e₁ ↔ i ∈ deleted e₂ := by
    intro i; simp only [deleted, List.mem_filterMap]
    constructor <;> (rintro ⟨e, he, h⟩; exact ⟨e, by simpa [same] using he, h⟩)
  have gone : ∀ i : Id, (deleted e₁).contains i = (deleted e₂).contains i := by
    intro i
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, deletes]
  simp only [text, visible, characters, canonical_eq same, gone]

end Pudding.Text
