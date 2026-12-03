import PuddingDB.StateProofs

/-! Three-way merges. `base` is the version that an author started from, `mine` is that version with their
edits, and `now` is the current version. The definitions only compare these three versions. The theorems
say that the code agrees with them exactly. -/

namespace PuddingDB.Repo
open Merkle Log Log.Model

/-! ### What a merge means -/

/-- Wherever `mine` is the same as `base`, keep what is there now. Everywhere else, use `mine`. -/
def State.merge (base mine now : State) : State where
  members scope v :=
    ((mine.members scope v ↔ base.members scope v) ∧ now.members scope v) ∨
      (¬ (mine.members scope v ↔ base.members scope v) ∧ mine.members scope v)
  pointer scope name :=
    if mine.pointer scope name = base.pointer scope name then now.pointer scope name else mine.pointer scope name

/-- Someone else has also removed a member that `mine` removes, and some edit in `mine` to this scope has
not already been made. -/
def State.MembersConflict (base mine now : State) (scope : String) : Prop :=
  (∃ v, base.members scope v ∧ ¬ mine.members scope v ∧ ¬ now.members scope v) ∧
  ∃ v, ¬ (mine.members scope v ↔ base.members scope v) ∧ ¬ (mine.members scope v ↔ now.members scope v)

/-- Both sides have moved one pointer, to different targets. -/
def State.PointersConflict (base mine now : State) (scope : String) : Prop :=
  ∃ name, mine.pointer scope name ≠ base.pointer scope name ∧ mine.pointer scope name ≠ now.pointer scope name ∧
    base.pointer scope name ≠ now.pointer scope name

def State.Conflict (base mine now : State) (scope : String) : Prop :=
  State.MembersConflict base mine now scope ∨ State.PointersConflict base mine now scope

/-- A proposal that makes sense, whatever it is applied to. -/
structure Valid (changes : List Change) (moves : List Move) : Prop where
  scopes : (changes.map Change.scope).Nodup
  scope : ∀ c ∈ changes, c.scope ≠ ""
  canonical : ∀ c ∈ changes, ∀ v ∈ c.add.toList ++ c.remove.toList, v.canonical = true
  values : ∀ c ∈ changes, (c.add.toList ++ c.remove.toList).Nodup
  names : (moves.map fun m => (m.scope, m.name)).Nodup
  name : ∀ m ∈ moves, m.scope ≠ "" ∧ m.name ≠ ""
  targets : ∀ m ∈ moves, m.target.all Target.canonical = true

/-! ### Planning a commit -/

/-- What is wrong with a proposal, if anything. -/
def invalid? (changes : List Change) (moves : List Move) : Option String :=
  if !(distinct (changes.map Change.scope) && changes.all (·.scope != "")) then
    some "Invalid or repeated scope"
  else if !(changes.all (fun c => (c.add.toList ++ c.remove.toList).all Value.canonical) &&
      moves.all (·.target.all Target.canonical)) then
    some "Value is not in canonical form"
  else if !(changes.all fun c => distinct (c.add.toList ++ c.remove.toList)) then
    some "Repeated or contradictory member"
  else if !(distinct (moves.map fun m => (m.scope, m.name)) && moves.all fun m => m.scope != "" && m.name != "") then
    some "Invalid or repeated pointer"
  else none

inductive Problem where
  | invalid (message : String)
  | conflict (scopes : List String)

/-- What is left to do for one change or move. -/
inductive Outcome (α : Type) where
  | done
  | todo (edit : α)
  | conflict (scope : String)

def Outcome.todo? : Outcome α → Option α
  | .todo edit => some edit
  | _ => none

def Outcome.conflict? : Outcome α → Option String
  | .conflict scope => some scope
  | _ => none

/-- Only differences from the base count as edits. -/
def decideChange (before now : Value → Bool) (c : Change) : Outcome Change :=
  let add := c.add.filter (!before ·)
  let remove := c.remove.filter before
  let missing := add.filter (!now ·)
  let remaining := remove.filter now
  if missing.isEmpty && remaining.isEmpty then .done
  else if remove.any (!now ·) then .conflict c.scope
  else .todo ⟨c.scope, missing, remaining⟩

def decideMove (before now : Option Target) (m : Move) : Outcome Move :=
  if m.target = before ∨ m.target = now then .done
  else if before ≠ now then .conflict m.scope
  else .todo m

section
variable {m : Type → Type} [Monad m]

/-- Equal links mean that both commits have the same state, so it only needs to be read once. -/
def sameState (a b : Option Commit) : Bool := a.map (·.state.link) = b.map (·.state.link)

@[specialize] def membersAt (store : Store m) (commit : Option Commit) (scope : String) : m (Std.HashSet Value) := do
  match commit with
  | none => return ∅
  | some c => return .ofList (← readMembers store c.state scope)

@[specialize] def pointerAt (store : Store m) (commit : Option Commit) (scope name : String) : m (Option Target) :=
  match commit with
  | none => return none
  | some c => readPointer store c.state scope name

@[specialize] def planChange (store : Store m) (base head : Option Commit) (c : Change) : m (Outcome Change) := do
  let now ← membersAt store head c.scope
  if sameState base head then return decideChange now.contains now.contains c
  let before ← membersAt store base c.scope
  return decideChange before.contains now.contains c

@[specialize] def planMove (store : Store m) (base head : Option Commit) (move : Move) : m (Outcome Move) := do
  let now ← pointerAt store head move.scope move.name
  let before ← pointerAt store base move.scope move.name
  return decideMove before now move

/-- Compare a proposal with the current version. Return the edits that are left to make, or the problem. -/
@[specialize] def plan (store : Store m) (base head : Option Commit) (changes : List Change) (moves : List Move) :
    m (Except Problem (List Change × List Move)) := do
  match invalid? changes moves with
  | some message => return .error (.invalid message)
  | none =>
    let changes ← changes.mapM (planChange store base head)
    let moves ← moves.mapM (planMove store base head)
    let conflicts := (changes.filterMap Outcome.conflict? ++ moves.filterMap Outcome.conflict?).eraseDups
    if conflicts.isEmpty then return .ok (changes.filterMap Outcome.todo?, moves.filterMap Outcome.todo?)
    else return .error (.conflict conflicts)

end

/-! ### Validity -/

theorem distinct_iff [BEq α] [LawfulBEq α] [Hashable α] {xs : List α} : distinct xs = true ↔ xs.Nodup := by
  refine ⟨distinct_nodup, fun nodup => ?_⟩
  have go : ∀ (xs : List α) (seen : Std.HashSet α), xs.Nodup → (∀ x ∈ xs, ¬ x ∈ seen) →
      distinctFrom xs seen = true := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro seen nodup unseen
      rw [List.nodup_cons] at nodup
      simp only [distinctFrom, Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem]
      refine ⟨unseen x (by simp), ih _ nodup.2 fun y hy => ?_⟩
      rw [Std.HashSet.mem_insert]
      rintro (eq | old)
      · have eq : x = y := by simpa using eq
        exact nodup.1 (eq ▸ hy)
      · exact unseen y (by simp [hy]) old
  exact go xs ∅ nodup (by simp)

/-- A proposal is rejected as invalid exactly when it is not valid. -/
theorem invalid?_none {changes : List Change} {moves : List Move} :
    invalid? changes moves = none ↔ Valid changes moves := by
  constructor
  · intro h
    unfold invalid? at h
    split at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    split at h; · contradiction
    rename_i h1 h2 h3 h4
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, distinct_iff,
      bne_iff_ne] at h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2.1, h3, h4.1, h4.2, h2.2⟩
  · intro h
    have h1 : (distinct (changes.map Change.scope) && changes.all (·.scope != "")) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, distinct_iff, bne_iff_ne]
      exact ⟨h.scopes, h.scope⟩
    have h2 : (changes.all (fun c => (c.add.toList ++ c.remove.toList).all Value.canonical) &&
        moves.all (·.target.all Target.canonical)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.canonical, h.targets⟩
    have h3 : (changes.all fun c => distinct (c.add.toList ++ c.remove.toList)) = true := by
      simp only [List.all_eq_true, distinct_iff]
      exact h.values
    have h4 : (distinct (moves.map fun m => (m.scope, m.name)) &&
        moves.all fun m => m.scope != "" && m.name != "") = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, distinct_iff, bne_iff_ne]
      exact ⟨h.names, h.name⟩
    simp only [invalid?, h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ### The author's version -/

theorem after_members {old : State} {changes : List Change} {moves : List Move}
    (scopes : (changes.map Change.scope).Nodup) {c : Change} (hc : c ∈ changes) (v : Value) :
    (old.after changes moves).members c.scope v ↔ (old.members c.scope v ∧ ¬ v ∈ c.remove) ∨ v ∈ c.add := by
  have only : ∀ c' ∈ changes, c'.scope = c.scope → c' = c := fun c' hc' eq => eq_of_nodup scopes hc' hc eq
  constructor
  · rintro (⟨hm, keep⟩ | ⟨c', hc', eq, hv⟩)
    · exact .inl ⟨hm, fun hv => keep ⟨c, hc, rfl, hv⟩⟩
    · exact .inr (only c' hc' eq ▸ hv)
  · rintro (⟨hm, keep⟩ | hv)
    · exact .inl ⟨hm, fun ⟨c', hc', eq, hv⟩ => keep (only c' hc' eq ▸ hv)⟩
    · exact .inr ⟨c, hc, rfl, hv⟩

theorem after_members_other {old : State} {changes : List Change} {moves : List Move} {scope : String}
    (none : ∀ c ∈ changes, c.scope ≠ scope) (v : Value) :
    (old.after changes moves).members scope v ↔ old.members scope v := by
  constructor
  · rintro (⟨hm, _⟩ | ⟨c, hc, eq, _⟩)
    · exact hm
    · exact absurd eq (none c hc)
  · exact fun hm => .inl ⟨hm, fun ⟨c, hc, eq, _⟩ => none c hc eq⟩

theorem after_pointer {old : State} {changes : List Change} {moves : List Move}
    (names : (moves.map fun m => (m.scope, m.name)).Nodup) {m : Move} (hm : m ∈ moves) :
    (old.after changes moves).pointer m.scope m.name = m.target := by
  simp only [State.after]
  split
  · rename_i m' found
    have same : m'.scope = m.scope ∧ m'.name = m.name := by simpa using List.find?_some found
    rw [eq_of_nodup names (List.mem_of_find?_eq_some found) hm (Prod.ext same.1 same.2)]
  · rename_i missing
    exact absurd (List.find?_eq_none.mp missing m hm) (by simp)

theorem after_pointer_other {old : State} {changes : List Change} {moves : List Move} {scope name : String}
    (none : ∀ m ∈ moves, ¬ (m.scope = scope ∧ m.name = name)) :
    (old.after changes moves).pointer scope name = old.pointer scope name := by
  simp only [State.after]
  split
  · rename_i m found
    exact absurd (by simpa using List.find?_some found) (none m (List.mem_of_find?_eq_some found))
  · rfl

/-! ### Each change and move -/

/-- What each outcome of a change means. -/
def ChangeOutcome (before now : Value → Prop) (c : Change) : Outcome Change → Prop
  | .done => (∀ v ∈ c.add, before v ∨ now v) ∧ ∀ v ∈ c.remove, before v → ¬ now v
  | .conflict scope => scope = c.scope ∧ (∃ v ∈ c.remove, before v ∧ ¬ now v) ∧
      ((∃ v ∈ c.add, ¬ before v ∧ ¬ now v) ∨ ∃ v ∈ c.remove, before v ∧ now v)
  | .todo c' => c'.scope = c.scope ∧ (∀ v ∈ c.remove, before v → now v) ∧
      (∀ v, v ∈ c'.add ↔ v ∈ c.add ∧ ¬ before v ∧ ¬ now v) ∧ ∀ v, v ∈ c'.remove ↔ v ∈ c.remove ∧ before v ∧ now v

theorem decideChange_outcome {before now : Value → Bool} {c : Change} :
    ChangeOutcome (before · = true) (now · = true) c (decideChange before now c) := by
  unfold decideChange
  simp only
  split
  · rename_i empty
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.filter_eq_empty_iff, Array.mem_filter] at empty
    refine ⟨fun v hv => ?_, fun v hv hb hn => ?_⟩
    · have := empty.1 v
      grind
    · exact absurd hn (by simpa using empty.2 v ⟨hv, hb⟩)
  · rename_i pending
    split
    · rename_i gone
      rw [Array.any_eq_true'] at gone
      obtain ⟨v, hv, hn⟩ := gone
      rw [Array.mem_filter] at hv
      refine ⟨rfl, ⟨v, hv.1, hv.2, by simpa using hn⟩, ?_⟩
      refine Classical.byContradiction fun none => pending ?_
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.filter_eq_empty_iff, Array.mem_filter]
      grind
    · rename_i kept
      refine ⟨rfl, fun v hv hb => ?_, fun v => ?_, fun v => ?_⟩
      · refine Classical.byContradiction fun hn => kept ?_
        rw [Array.any_eq_true']
        exact ⟨v, Array.mem_filter.mpr ⟨hv, hb⟩, by simpa using hn⟩
      · simp only [Array.mem_filter]; grind
      · simp only [Array.mem_filter]; grind

def MoveOutcome (before now : Option Target) (m : Move) : Outcome Move → Prop
  | .done => m.target = before ∨ m.target = now
  | .conflict scope => scope = m.scope ∧ m.target ≠ before ∧ m.target ≠ now ∧ before ≠ now
  | .todo m' => m' = m ∧ m.target ≠ before ∧ m.target ≠ now ∧ before = now

theorem decideMove_outcome {before now : Option Target} {m : Move} :
    MoveOutcome before now m (decideMove before now m) := by
  unfold decideMove
  split
  · rename_i h; exact h
  · rename_i h
    rw [not_or] at h
    split
    · rename_i different; exact ⟨rfl, h.1, h.2, different⟩
    · rename_i same; exact ⟨rfl, h.1, h.2, by simpa using same⟩

/-! ### The whole proposal -/

section Decide
variable {base now : State} {changes : List Change} {moves : List Move}
  {f : Change → Outcome Change} {g : Move → Outcome Move}

theorem membersConflict_iff (valid : Valid changes moves)
    (hf : ∀ c ∈ changes, ChangeOutcome (base.members c.scope) (now.members c.scope) c (f c)) (scope : String) :
    State.MembersConflict base (base.after changes moves) now scope ↔ ∃ c ∈ changes, f c = .conflict scope := by
  have disjoint : ∀ c ∈ changes, ∀ v ∈ c.add, ¬ v ∈ c.remove := by
    intro c hc v ha hr
    have := (List.nodup_append.mp (valid.values c hc)).2.2
    exact this v (Array.mem_toList_iff.mpr ha) v (Array.mem_toList_iff.mpr hr) rfl
  constructor
  · rintro ⟨⟨v, hb, hm, hn⟩, w, edited, pending⟩
    by_cases any : ∃ c ∈ changes, c.scope = scope
    · obtain ⟨c, hc, rfl⟩ := any
      refine ⟨c, hc, ?_⟩
      have out := hf c hc
      have dis := disjoint c hc
      rw [after_members valid.scopes hc] at hm edited pending
      cases h : f c with
      | done =>
        rw [h] at out
        obtain ⟨o1, o2⟩ := out
        have := o1 w
        have := o2 w
        grind
      | todo c' =>
        rw [h] at out
        have := out.2.1 v
        grind
      | conflict s =>
        rw [h] at out
        rw [out.1]
    · have none : ∀ c ∈ changes, c.scope ≠ scope := fun c hc eq => any ⟨c, hc, eq⟩
      exact absurd (after_members_other none w) edited
  · rintro ⟨c, hc, h⟩
    have out := hf c hc
    have dis := disjoint c hc
    rw [h] at out
    obtain ⟨rfl, ⟨v, hv, hb, hn⟩, rest⟩ := out
    refine ⟨⟨v, hb, ?_, hn⟩, ?_⟩
    · rw [after_members valid.scopes hc]
      have := dis v
      grind
    · rcases rest with ⟨w, hw, hb, hn⟩ | ⟨w, hw, hb, hn⟩
      · refine ⟨w, ?_, ?_⟩ <;> rw [after_members valid.scopes hc] <;> grind
      · have := dis w
        refine ⟨w, ?_, ?_⟩ <;> rw [after_members valid.scopes hc] <;> grind

theorem pointersConflict_iff (valid : Valid changes moves)
    (hg : ∀ m ∈ moves, MoveOutcome (base.pointer m.scope m.name) (now.pointer m.scope m.name) m (g m))
    (scope : String) :
    State.PointersConflict base (base.after changes moves) now scope ↔ ∃ m ∈ moves, g m = .conflict scope := by
  constructor
  · rintro ⟨name, edited, pending, moved⟩
    by_cases any : ∃ m ∈ moves, m.scope = scope ∧ m.name = name
    · obtain ⟨m, hm, rfl, rfl⟩ := any
      rw [after_pointer valid.names hm] at edited pending
      refine ⟨m, hm, ?_⟩
      have out := hg m hm
      cases h : g m with
      | done => rw [h] at out; exact (out.elim edited pending).elim
      | todo m' => rw [h] at out; exact absurd out.2.2.2 moved
      | conflict s => rw [h] at out; rw [out.1]
    · exact absurd (after_pointer_other fun m hm eq => any ⟨m, hm, eq⟩) edited
  · rintro ⟨m, hm, h⟩
    have out := hg m hm
    rw [h] at out
    obtain ⟨rfl, edited, pending, moved⟩ := out
    exact ⟨m.name, by rwa [after_pointer valid.names hm], by rwa [after_pointer valid.names hm], moved⟩

theorem mem_todo {xs : List α} {f : α → Outcome β} {y : β} :
    y ∈ (xs.map f).filterMap Outcome.todo? ↔ ∃ x ∈ xs, f x = .todo y := by
  rw [List.filterMap_map]
  simp only [List.mem_filterMap, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, eq⟩
    refine ⟨x, hx, ?_⟩
    cases h : f x <;> simp_all [Outcome.todo?]
  · rintro ⟨x, hx, eq⟩
    exact ⟨x, hx, by rw [eq]; rfl⟩

theorem mem_conflict {xs : List α} {f : α → Outcome β} {scope : String} :
    scope ∈ (xs.map f).filterMap Outcome.conflict? ↔ ∃ x ∈ xs, f x = .conflict scope := by
  rw [List.filterMap_map]
  simp only [List.mem_filterMap, Function.comp_apply]
  constructor
  · rintro ⟨x, hx, eq⟩
    refine ⟨x, hx, ?_⟩
    cases h : f x <;> simp_all [Outcome.conflict?]
  · rintro ⟨x, hx, eq⟩
    exact ⟨x, hx, by rw [eq]; rfl⟩

theorem todo_nodup {xs : List α} {f : α → Outcome α} {key : α → κ} (nodup : (xs.map key).Nodup)
    (same : ∀ x ∈ xs, ∀ y, f x = .todo y → key y = key x) :
    (((xs.map f).filterMap Outcome.todo?).map key).Nodup := by
  have sub : (((xs.map f).filterMap Outcome.todo?).map key).Sublist (xs.map key) := by
    clear nodup
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have rest := ih fun y hy => same y (by simp [hy])
      rw [List.map_cons, List.map_cons, List.filterMap_cons]
      cases h : f x with
      | todo y =>
        simp only [Outcome.todo?, List.map_cons]
        rw [same x (by simp) y h]
        exact rest.cons_cons _
      | done | conflict => exact rest.cons _
  exact sub.nodup nodup

/-- If nothing conflicts, the edits that are left give exactly the merge, and they are all allowed. -/
theorem todo_merge (valid : Valid changes moves)
    (hf : ∀ c ∈ changes, ChangeOutcome (base.members c.scope) (now.members c.scope) c (f c))
    (hg : ∀ m ∈ moves, MoveOutcome (base.pointer m.scope m.name) (now.pointer m.scope m.name) m (g m))
    (noF : ∀ c ∈ changes, ∀ scope, f c ≠ .conflict scope) (noG : ∀ m ∈ moves, ∀ scope, g m ≠ .conflict scope) :
    let cs := (changes.map f).filterMap Outcome.todo?
    let ms := (moves.map g).filterMap Outcome.todo?
    now.after cs ms = State.merge base (base.after changes moves) now ∧ now.Allows cs ms := by
  intro cs ms
  have scopeOf : ∀ c ∈ changes, ∀ c', f c = .todo c' → c'.scope = c.scope := by
    intro c hc c' h
    have out := hf c hc
    rw [h] at out
    exact out.1
  have moveOf : ∀ m ∈ moves, ∀ m', g m = .todo m' → m' = m := by
    intro m hm m' h
    have out := hg m hm
    rw [h] at out
    exact out.1
  have scopes : (cs.map Change.scope).Nodup := todo_nodup valid.scopes scopeOf
  have names : (ms.map fun m => (m.scope, m.name)).Nodup :=
    todo_nodup valid.names fun m hm m' h => by rw [moveOf m hm m' h]
  refine ⟨?_, scopes, ?_, ?_, names, ?_⟩
  · apply State.ext
    · funext scope v
      apply propext
      simp only [State.merge]
      by_cases any : ∃ c ∈ changes, c.scope = scope
      · obtain ⟨c, hc, rfl⟩ := any
        have out := hf c hc
        have dis : v ∈ c.add → ¬ v ∈ c.remove := by
          intro ha hr
          have := (List.nodup_append.mp (valid.values c hc)).2.2
          exact this v (Array.mem_toList_iff.mpr ha) v (Array.mem_toList_iff.mpr hr) rfl
        rw [after_members valid.scopes hc]
        cases h : f c with
        | conflict scope => exact absurd h (noF c hc scope)
        | done =>
          rw [h] at out
          have none : ∀ c' ∈ cs, c'.scope ≠ c.scope := by
            intro c' hc' eq
            obtain ⟨c2, hc2, h2⟩ := mem_todo.mp hc'
            have := eq_of_nodup valid.scopes hc2 hc ((scopeOf c2 hc2 c' h2).symm.trans eq)
            rw [this, h] at h2
            cases h2
          rw [after_members_other none]
          have := out.1 v
          have := out.2 v
          grind
        | todo c' =>
          rw [h] at out
          have hc' : c' ∈ cs := mem_todo.mpr ⟨c, hc, h⟩
          rw [← out.1, after_members scopes hc', out.1]
          have := out.2.1 v
          have := out.2.2.1 v
          have := out.2.2.2 v
          grind
      · have none : ∀ c ∈ changes, c.scope ≠ scope := fun c hc eq => any ⟨c, hc, eq⟩
        have none' : ∀ c' ∈ cs, c'.scope ≠ scope := by
          intro c' hc' eq
          obtain ⟨c, hc, h⟩ := mem_todo.mp hc'
          exact none c hc ((scopeOf c hc c' h).symm.trans eq)
        rw [after_members_other none', after_members_other none]
        grind
    · funext scope name
      simp only [State.merge]
      by_cases any : ∃ m ∈ moves, m.scope = scope ∧ m.name = name
      · obtain ⟨m, hm, rfl, rfl⟩ := any
        have out := hg m hm
        rw [after_pointer valid.names hm]
        cases h : g m with
        | conflict scope => exact absurd h (noG m hm scope)
        | done =>
          rw [h] at out
          have none : ∀ m' ∈ ms, ¬ (m'.scope = m.scope ∧ m'.name = m.name) := by
            intro m' hm' eq
            obtain ⟨m2, hm2, h2⟩ := mem_todo.mp hm'
            have same := moveOf m2 hm2 m' h2
            subst same
            have := eq_of_nodup valid.names hm2 hm (Prod.ext eq.1 eq.2)
            rw [this, h] at h2
            cases h2
          rw [after_pointer_other none]
          split
          · rfl
          · rename_i edited
            exact (out.resolve_left edited).symm
        | todo m' =>
          rw [h] at out
          obtain ⟨rfl, edited, _⟩ := out
          rw [after_pointer names (mem_todo.mpr ⟨m', hm, h⟩), ite_eq_right edited]
      · have none : ∀ m ∈ moves, ¬ (m.scope = scope ∧ m.name = name) := fun m hm eq => any ⟨m, hm, eq⟩
        have none' : ∀ m' ∈ ms, ¬ (m'.scope = scope ∧ m'.name = name) := by
          intro m' hm' eq
          obtain ⟨m, hm, h⟩ := mem_todo.mp hm'
          exact none m hm (moveOf m hm m' h ▸ eq)
        rw [after_pointer_other none', after_pointer_other none, ite_eq_left rfl]
  · intro c' hc' v hv
    obtain ⟨c, hc, h⟩ := mem_todo.mp hc'
    have out := hf c hc
    rw [h] at out
    rw [out.1]
    exact ((out.2.2.2 v).mp hv).2.2
  · intro c' hc' v hv
    obtain ⟨c, hc, h⟩ := mem_todo.mp hc'
    have out := hf c hc
    rw [h] at out
    rw [out.1]
    exact ((out.2.2.1 v).mp hv).2.2
  · intro m' hm' deleted
    obtain ⟨m, hm, h⟩ := mem_todo.mp hm'
    have out := hg m hm
    rw [h] at out
    obtain ⟨rfl, _, pending, _⟩ := out
    cases hp : now.pointer m'.scope m'.name with
    | none => exact absurd (deleted.trans hp.symm) pending
    | some => rfl

end Decide

/-! ### The code -/

/-- A stored state has only one meaning. -/
theorem HoldsState.unique {s : Model} (good : s.Good) {link : Link} {a b : State} (ha : HoldsState s link a)
    (hb : HoldsState s link b) : a = b := by
  let layout : Layout := ⟨fun _ _ => 0, fun _ _ => none⟩
  have ha : HoldsState s (⟨link, 0⟩ : Stored).link a := ha
  have hb : HoldsState s (⟨link, 0⟩ : Stored).link b := hb
  apply State.ext
  · funext scope v
    obtain ⟨xs, first, _, hx⟩ := reads_members (layout := layout) good ha scope
    obtain ⟨ys, second, _, hy⟩ := reads_members (layout := layout) good hb scope
    rw [first] at second
    cases second
    exact propext ((hx v).symm.trans (hy v))
  · funext scope name
    obtain ⟨_, first, rfl⟩ := reads_pointer (layout := layout) good ha scope name
    obtain ⟨_, second, eq⟩ := reads_pointer (layout := layout) good hb scope name
    rw [first] at second
    cases second
    exact eq

theorem sameState_eq {s : Model} (good : s.Good) {a b : Option Commit} {sa sb : State} (ha : HoldsHead s a sa)
    (hb : HoldsHead s b sb) (same : sameState a b = true) : sa = sb := by
  simp only [sameState, decide_eq_true_eq] at same
  cases a <;> cases b <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at same
  · exact (show sa = .empty from ha).trans (show sb = .empty from hb).symm
  · exact HoldsState.unique good ha.2 (same ▸ hb.2)

section Code
variable {s : Model} {layout : Layout} {base head : Option Commit} {before now : State}

theorem reads_membersAt (good : s.Good) {commit : Option Commit} {st : State} (h : HoldsHead s commit st)
    (scope : String) : Reads (membersAt (store layout) commit scope) s fun found =>
      ∀ v, found.contains v = true ↔ st.members scope v := by
  cases commit with
  | none =>
    have h : st = .empty := h
    subst h
    exact .pure (by simp [State.empty])
  | some c =>
    refine .bind (reads_members good h.2 scope) fun vs hv => .pure fun v => ?_
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact hv.2 v

theorem reads_pointerAt (good : s.Good) {commit : Option Commit} {st : State} (h : HoldsHead s commit st)
    (scope name : String) : Reads (pointerAt (store layout) commit scope name) s (· = st.pointer scope name) := by
  cases commit with
  | none =>
    have h : st = .empty := h
    subst h
    exact .pure rfl
  | some c => exact reads_pointer good h.2 scope name

theorem outcome_congr {b b' n n' : Value → Prop} (hb : ∀ v, b v ↔ b' v) (hn : ∀ v, n v ↔ n' v) {c : Change}
    {o : Outcome Change} (h : ChangeOutcome b n c o) : ChangeOutcome b' n' c o := by
  have hb : b = b' := funext fun v => propext (hb v)
  have hn : n = n' := funext fun v => propext (hn v)
  rwa [← hb, ← hn]

theorem reads_planChange (good : s.Good) (hb : HoldsHead s base before) (hn : HoldsHead s head now) (c : Change) :
    Reads (planChange (store layout) base head c) s
      (ChangeOutcome (before.members c.scope) (now.members c.scope) c) := by
  unfold planChange
  refine .bind (reads_membersAt good hn c.scope) fun found hf => ?_
  split
  · rename_i same
    have same := sameState_eq good hb hn same
    subst same
    exact .pure (outcome_congr hf hf decideChange_outcome)
  · exact .bind (reads_membersAt good hb c.scope) fun old ho => .pure (outcome_congr ho hf decideChange_outcome)

theorem reads_planMove (good : s.Good) (hb : HoldsHead s base before) (hn : HoldsHead s head now) (m : Move) :
    Reads (planMove (store layout) base head m) s
      (MoveOutcome (before.pointer m.scope m.name) (now.pointer m.scope m.name) m) := by
  refine .bind (reads_pointerAt good hn m.scope m.name) fun a ha => ?_
  refine .bind (reads_pointerAt good hb m.scope m.name) fun b hb => .pure ?_
  subst ha hb
  exact decideMove_outcome

theorem reads_outcomes {f : α → Run (Outcome β)} {post : α → Outcome β → Prop} {xs : List α}
    (h : ∀ x ∈ xs, Reads (f x) s (post x)) :
    Reads (xs.mapM f) s fun ys => ∃ g : α → Outcome β, ys = xs.map g ∧ ∀ x ∈ xs, post x (g x) := by
  have each : ∀ x, ∃ y, x ∈ xs → f x s = .ok (y, s) ∧ post x y := by
    intro x
    by_cases hx : x ∈ xs
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨.done, fun h => absurd h hx⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice each
  exact (Reads.mapM fun x hx => ⟨g x, (hg x hx).1, rfl⟩).weaken fun ys hy =>
    ⟨g, hy, fun x hx => (hg x hx).2⟩

/-- What each result of planning means. Planning always succeeds, so this covers every proposal. -/
def Planned (before now : State) (changes : List Change) (moves : List Move) :
    Except Problem (List Change × List Move) → Prop
  | .error (.invalid _) => ¬ Valid changes moves
  | .error (.conflict scopes) => Valid changes moves ∧ scopes ≠ [] ∧
      ∀ scope, scope ∈ scopes ↔ State.Conflict before (before.after changes moves) now scope
  | .ok (changes', moves') => Valid changes moves ∧
      (∀ scope, ¬ State.Conflict before (before.after changes moves) now scope) ∧
      now.after changes' moves' = State.merge before (before.after changes moves) now ∧
      now.Allows changes' moves'

theorem reads_plan (good : s.Good) (hb : HoldsHead s base before) (hn : HoldsHead s head now)
    (changes : List Change) (moves : List Move) :
    Reads (plan (store layout) base head changes moves) s (Planned before now changes moves) := by
  unfold plan
  cases check : invalid? changes moves with
  | some message =>
    refine .pure fun valid => ?_
    rw [invalid?_none.mpr valid] at check
    cases check
  | none =>
    have valid := invalid?_none.mp check
    refine .bind (reads_outcomes fun c _ => reads_planChange good hb hn c) fun cs hcs => ?_
    obtain ⟨f, rfl, hf⟩ := hcs
    refine .bind (reads_outcomes fun m _ => reads_planMove good hb hn m) fun ms hms => ?_
    obtain ⟨g, rfl, hg⟩ := hms
    have conflicts : ∀ scope, scope ∈ ((changes.map f).filterMap Outcome.conflict? ++
        (moves.map g).filterMap Outcome.conflict?).eraseDups ↔
        State.Conflict before (before.after changes moves) now scope := by
      intro scope
      rw [List.mem_eraseDups, List.mem_append, mem_conflict, mem_conflict, State.Conflict,
        membersConflict_iff valid hf, pointersConflict_iff valid hg]
    simp only
    split
    · rename_i empty
      rw [List.isEmpty_iff] at empty
      have none : ∀ scope, ¬ State.Conflict before (before.after changes moves) now scope := by
        intro scope h
        have := (conflicts scope).mpr h
        rw [empty] at this
        simp at this
      refine .pure ⟨valid, none, todo_merge valid hf hg ?_ ?_⟩
      · exact fun c hc scope h => none scope (.inl ((membersConflict_iff valid hf scope).mpr ⟨c, hc, h⟩))
      · exact fun m hm scope h => none scope (.inr ((pointersConflict_iff valid hg scope).mpr ⟨m, hm, h⟩))
    · rename_i some
      exact .pure ⟨valid, by simpa using some, conflicts⟩

/-- From a proposal to the stored commit. If planning finds no problem and the commit succeeds, the new
version is exactly the merge, whatever is stored afterwards. -/
theorem publish_exact {t u v : Model} {changes changes' : List Change} {moves moves' : List Move}
    {author message : String} {parent : Option Link} {r : Stored} (good : s.Good)
    (hb : HoldsHead s base before) (hn : HoldsHead s head now)
    (planned : plan (store layout) base head changes moves s = .ok (.ok (changes', moves'), t))
    (between : t.Le u) (goodu : u.Good)
    (made : makeCommit (store layout) head author message changes' moves' parent u = .ok (r, v)) :
    Valid changes moves ∧ (∀ scope, ¬ State.Conflict before (before.after changes moves) now scope) ∧
    ∀ w : Model, v.Le w → HoldsHead w head now ∧ ∃ state,
      HoldsState w state.link (State.merge before (before.after changes moves) now) ∧
      readCommit (store layout) r.link w =
        .ok (⟨r.hash, r.link, state, head.map Commit.link, parent, author, message⟩, w) := by
  obtain ⟨result, eq, valid, none, merge, _⟩ : ∃ result, plan (store layout) base head changes moves s =
      .ok (result, s) ∧ Planned before now changes moves (.ok (changes', moves')) := by
    obtain ⟨result, eq, h⟩ := reads_plan (layout := layout) good hb hn changes moves
    refine ⟨result, eq, ?_⟩
    rw [eq] at planned
    cases planned
    exact h
  rw [eq] at planned
  cases planned
  refine ⟨valid, none, fun w later => ?_⟩
  obtain ⟨_, old, state, holds, read⟩ := commit_exact goodu (hn.mono between) made later
  exact ⟨old, state, merge ▸ holds, read⟩

end Code

/-! ### One pointer moved alone -/

/-- A commit that only moves one pointer, away from where it was at the base. After the merge, that pointer
is where the move says, and every member and every other pointer is as it is now. The move conflicts exactly
when someone else has also moved that pointer since the base, to somewhere else. -/
theorem merge_one_move {before now : State} {m : Move} (moved : m.target ≠ before.pointer m.scope m.name) :
    (State.merge before (before.after [] [m]) now).pointer m.scope m.name = m.target ∧
    (∀ scope name, ¬ (scope = m.scope ∧ name = m.name) →
      (State.merge before (before.after [] [m]) now).pointer scope name = now.pointer scope name) ∧
    (∀ scope v, (State.merge before (before.after [] [m]) now).members scope v ↔ now.members scope v) ∧
    (State.PointersConflict before (before.after [] [m]) now m.scope ↔
      now.pointer m.scope m.name ≠ before.pointer m.scope m.name ∧ m.target ≠ now.pointer m.scope m.name) := by
  have here : (before.after [] [m]).pointer m.scope m.name = m.target :=
    after_pointer (by simp) (List.mem_singleton_self m)
  have other : ∀ scope name, ¬ (scope = m.scope ∧ name = m.name) →
      (before.after [] [m]).pointer scope name = before.pointer scope name := fun scope name ne =>
    after_pointer_other fun m' hm' eq => ne (by
      rw [List.mem_singleton] at hm'
      subst hm'
      exact ⟨eq.1.symm, eq.2.symm⟩)
  refine ⟨?_, fun scope name ne => ?_, fun scope v => ?_, ?_⟩
  · simp only [State.merge, here, moved, ↓reduceIte]
  · simp only [State.merge, other scope name ne, ↓reduceIte]
  · simp [State.merge, State.after]
  · constructor
    · rintro ⟨name, mine, ne, base⟩
      by_cases h : name = m.name
      · subst h
        rw [here] at mine ne
        exact ⟨fun e => base e.symm, ne⟩
      · exact absurd (other _ _ fun e => h e.2) mine
    · rintro ⟨changed, ne⟩
      exact ⟨m.name, by rw [here]; exact moved, by rw [here]; exact ne, fun e => changed e.symm⟩

end PuddingDB.Repo
