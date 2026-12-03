import PuddingCore.Content
import PuddingDB.History

/-! The published site. Each page is a pointer in the public scope, named by the page's address, and its
target is the page. A pointer name has one target, so the site cannot hold two pages at one address.

Publishing or taking down a page moves one pointer. If two people change the same address at the same
time, the second commit is refused as a conflict, rather than both being kept (`Repo.merge_one_move`).
Applications that work on a whole snapshot of the site see the pages as values, and `moves` turns their
edits back into pointer moves (`moves_exact`). -/

namespace Pudding.Site
open PuddingDB PuddingDB.Repo

def target (page : Page) : Target := { value := encode page }

/-- The page a pointer holds, if its target is a page whose address is the pointer's name. -/
def pageAt (pointer : String × Target) : Option Page :=
  match (decode pointer.2.value : Except String Page) with
  | .ok page => if page.path = pointer.1 then some page else none
  | .error _ => none

/-- The pages among a scope's pointers. -/
def pagesOf (pointers : List (String × Target)) : List Page := pointers.filterMap pageAt

/-- Whether `before` already has this page at its address. -/
def unchanged (before : List Page) (p : Page) : Bool :=
  before.any fun q => q.path == p.path && target q == target p

/-- The moves that turn the pages `before` into `next`. Two pages of `next` with one address are an error. -/
def moves (before next : List Page) : Except String (List Move) :=
  if distinct (next.map Page.path) then
    .ok <| (next.filter (!unchanged before ·)).map (fun p => ⟨publicScope, p.path, some (target p)⟩) ++
      (before.filter fun p => !next.any (·.path == p.path)).map fun p => ⟨publicScope, p.path, none⟩
  else .error "Two pages have the same address."

/-- The site's pages in a version. -/
def pages (v : History.Version) : IO (Array Page) := do
  match v.log, v.commit with
  | some log, some commit => return (pagesOf (← Repo.pointers log commit publicScope).toList).toArray
  | _, _ => return #[]

/-! ### One page per address -/

theorem pageAt_path {x : String × Target} {p : Page} (h : pageAt x = some p) : p.path = x.1 := by
  unfold pageAt at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Pointer names are distinct, so the pages read from them have distinct addresses. -/
theorem pagesOf_nodup : ∀ {ps : List (String × Target)}, (ps.map Prod.fst).Nodup →
    ((pagesOf ps).map Page.path).Nodup
  | [], _ => by simp [pagesOf]
  | x :: rest, h => by
    obtain ⟨fresh, h'⟩ := List.nodup_cons.mp h
    have ih := pagesOf_nodup h'
    unfold pagesOf at ih ⊢
    rw [List.filterMap_cons]
    cases hx : pageAt x with
    | none => exact ih
    | some p =>
      refine List.nodup_cons.mpr ⟨fun mem => fresh ?_, ih⟩
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp mem
      obtain ⟨y, hy, hyq⟩ := List.mem_filterMap.mp hq
      rw [← pageAt_path hx, ← eq, pageAt_path hyq]
      exact List.mem_map_of_mem hy

/-! ### Editing a snapshot -/

theorem key_nodup {l : List Page} (h : (l.map Page.path).Nodup) :
    (l.map fun p => ((publicScope, p.path) : String × String)).Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map] at h ⊢
  exact h.imp fun ne e => ne (Prod.mk.inj e).2

theorem inj_of_nodup_map {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with xa | ina <;> rcases List.mem_cons.mp hb with xb | inb
    · rw [xa, xb]
    · subst xa; exact absurd (by rw [e]; exact List.mem_map_of_mem inb) h.1
    · subst xb; exact absurd (by rw [← e]; exact List.mem_map_of_mem ina) h.1
    · exact inj_of_nodup_map h.2 ina inb e

/-- The moves name each address once, so a commit can make them. -/
theorem moves_names {before next : List Page} {ms : List Move} (nodup : (before.map Page.path).Nodup)
    (h : moves before next = .ok ms) : (ms.map fun m => (m.scope, m.name)).Nodup := by
  unfold moves at h
  split at h
  · rename_i distinctNext
    cases h
    have nextNodup := distinct_iff.mp distinctNext
    simp only [List.map_append, List.map_map, Function.comp_def]
    rw [List.nodup_append]
    refine ⟨key_nodup (List.Nodup.sublist (List.filter_sublist.map _) nextNodup),
      key_nodup (List.Nodup.sublist (List.filter_sublist.map _) nodup), ?_⟩
    intro a ha b hb eq
    simp only [List.mem_map, List.mem_filter] at ha hb
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ha
    obtain ⟨q, ⟨_, gone⟩, rfl⟩ := hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at gone
    exact gone p hp (Prod.mk.inj eq).2
  · cases h

/-- Making the moves gives exactly the edited pages: each page of `next` is at its address, and every
other address of `before` is empty. -/
theorem moves_exact {old : State} {before next : List Page} {ms : List Move}
    (nodup : (before.map Page.path).Nodup) (h : moves before next = .ok ms)
    (holds : ∀ p ∈ before, old.pointer publicScope p.path = some (target p)) :
    (∀ p ∈ next, (old.after [] ms).pointer publicScope p.path = some (target p)) ∧
    (∀ p ∈ before, (∀ q ∈ next, q.path ≠ p.path) → (old.after [] ms).pointer publicScope p.path = none) := by
  have names := moves_names nodup h
  unfold moves at h
  split at h
  · rename_i distinctNext
    have nextNodup := distinct_iff.mp distinctNext
    cases h
    constructor
    · intro p hp
      cases kept : unchanged before p with
      | true =>
        -- The page is already there, and no move names its address.
        obtain ⟨q, hq, same⟩ := List.any_eq_true.mp kept
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        rw [after_pointer_other, ← same.1, holds q hq, same.2]
        intro m hm ⟨_, eq⟩
        simp only [List.mem_append, List.mem_map, List.mem_filter] at hm
        rcases hm with ⟨r, ⟨hr, fresh⟩, rfl⟩ | ⟨r, ⟨_, gone⟩, rfl⟩
        · -- Another page of `next` at this address would make two.
          have : r = p := inj_of_nodup_map nextNodup hr hp eq
          subst this
          simp [kept] at fresh
        · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at gone
          exact gone p hp eq.symm
      | false =>
        refine after_pointer names (m := ⟨publicScope, p.path, some (target p)⟩) ?_
        simp only [List.mem_append, List.mem_map, List.mem_filter]
        exact .inl ⟨p, ⟨hp, by simp [kept]⟩, rfl⟩
    · intro p hp missing
      refine after_pointer names (m := ⟨publicScope, p.path, none⟩) ?_
      simp only [List.mem_append, List.mem_map, List.mem_filter]
      refine .inr ⟨p, ⟨hp, ?_⟩, rfl⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq]
      exact fun q hq eq => missing q hq eq
  · cases h

end Pudding.Site
