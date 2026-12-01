import PuddingDB.Model

/-! Nodes whose edges have names that are used only once. States, pointer targets and commits are all
stored this way. -/

namespace PuddingDB
open Merkle Log

abbrev Fields := List (Atom × Stored)

section
variable {m : Type → Type} [Monad m]

@[specialize] def putFields (store : Store m) (fields : Fields) (older : Option Nat := none) : m Stored := do
  store.putNode (← fields.mapM fun (name, child) => return (← store.putAtom name, child)) older

@[specialize] def readFields (store : Store m) (link : Link) : m Fields := do
  let .at offset := link | store.fail "damaged database: expected a node"
  (← store.node offset).mapM fun (edge, child) => do
    let some name ← store.atom? edge | store.fail "damaged database: invalid edge"
    return (name, ← store.stored child)

end

/-! ### Looking up names -/

theorem lookup_iff [BEq κ] [LawfulBEq κ] {xs : List (κ × β)} (nodup : (xs.map Prod.fst).Nodup) {k : κ} {v : β} :
    xs.lookup k = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.map_cons, List.nodup_cons] at nodup
    by_cases h : k = a
    · subst h
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · exact fun h => .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem h) nodup.1
    · have : (k == a) = false := by simpa using h
      simp [List.lookup_cons, this, ih nodup.2, h]

theorem lookup_perm [BEq κ] [LawfulBEq κ] {xs ys : List (κ × β)} (nodup : (xs.map Prod.fst).Nodup)
    (perm : ys.Perm xs) (k : κ) : ys.lookup k = xs.lookup k := by
  have nodup' := (perm.map Prod.fst).nodup_iff.mpr nodup
  apply Option.ext
  intro v
  rw [lookup_iff nodup, lookup_iff nodup', perm.mem_iff]

/-! ### What a stored node means -/

namespace Log.Model

/-- A link holds these named children, in any order. -/
def HoldsFields (s : Model) (link : Link) (fields : Fields) : Prop :=
  ∃ i h links, ∃ parts : List (Stored × Atom × Stored), link = .at i ∧ s.objects i = some (.node h links) ∧
    links.Perm (parts.map fun p => (p.1.link, p.2.2.link)) ∧ parts.map Prod.snd = fields ∧
    ∀ p ∈ parts, s.Valid p.1 ∧ p.1.hash = atomHash p.2.1 ∧ s.atomAt? p.1.link = some p.2.1 ∧ s.Valid p.2.2

theorem HoldsFields.mono {s t : Model} (le : s.Le t) {link : Link} {fields : Fields}
    (h : s.HoldsFields link fields) : t.HoldsFields link fields := by
  obtain ⟨i, hash, links, parts, link, found, perm, eq, all⟩ := h
  exact ⟨i, hash, links, parts, link, le _ _ found, perm, eq, fun p hp =>
    ⟨le.valid (all p hp).1, (all p hp).2.1, le.atomAt? (all p hp).2.2.1, le.valid (all p hp).2.2.2⟩⟩

/-- The hash of a node with these names and child hashes. -/
def fieldsHash (fields : Fields) : Hash := nodeHash (fields.map fun f => (atomHash f.1, f.2.hash))

theorem HoldsFields.hash {s : Model} (good : s.Good) {r : Stored} {fields : Fields} (valid : s.Valid r)
    (h : s.HoldsFields r.link fields) : r.hash = fieldsHash fields := by
  obtain ⟨i, hash, links, parts, link, found, perm, rfl, all⟩ := h
  rw [hash_of_links good (parts := parts.map fun p => (p.1, p.2.2)) valid link found]
  · simp only [fieldsHash, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => by simp [(all p hp).2.1]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨(all p hp).1, (all p hp).2.2.2⟩
  · rw [List.map_map]; exact perm

theorem reads_readFields {s : Model} {layout : Layout} {link : Link} {fields : Fields}
    (h : s.HoldsFields link fields) :
    Reads (readFields (store layout) link) s fun found => found.Perm fields := by
  obtain ⟨i, hash, links, parts, rfl, found, perm, rfl, all⟩ := h
  obtain ⟨order, orderPerm, rfl⟩ := perm_map perm rfl
  refine .bind (reads_node found).2 fun edges he => ?_
  subst he
  refine (Reads.mapM_map (g := Prod.snd) fun p hp => ?_).weaken fun r hr => ?_
  · have := all p (orderPerm.mem_iff.mp hp)
    refine .bind (reads_atom? this.2.2.1) fun a ha => ?_
    subst ha
    refine .bind (reads_stored this.2.2.2) fun x hx => .pure ?_
    simp [hx]
  · subst hr
    exact orderPerm.map _

theorem meets_putFields {s : Model} {layout : Layout} {fields : Fields} {older : Option Nat}
    (valid : ∀ f ∈ fields, s.Valid f.2) :
    Meets (putFields (store layout) fields older) s fun r t =>
      t.Valid r ∧ t.HoldsFields r.link fields := by
  refine .bind (Meets.mapM (post := fun (f : Atom × Stored) (e : Stored × Stored) t =>
    e.2 = f.2 ∧ t.Valid e.1 ∧ e.1.hash = atomHash f.1 ∧ t.atomAt? e.1.link = some f.1 ∧ t.Valid f.2) ?_ ?_)
    fun edges t _ _ h => ?_
  · rintro _ _ _ _ le ⟨eq, edge, hash, atom, child⟩
    exact ⟨eq, le.valid edge, hash, le.atomAt? atom, le.valid child⟩
  · rintro ⟨name, child⟩ hf t _ le
    refine .bind meets_putAtom fun a u _ le' ha => .pure fun _ => ?_
    exact ⟨rfl, ha.1, ha.2.1, ha.2.2, (le.trans le').valid (valid _ hf)⟩
  · obtain ⟨pairs, rfl, rfl, all⟩ := h
    refine (meets_putNode ?_).weaken fun r u _ le h => ?_
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have := all p hp
      exact ⟨this.2.1, this.1 ▸ this.2.2.2.2⟩
    · obtain ⟨valid, _, i, links, link, found, perm⟩ := h
      refine ⟨valid, i, _, links, pairs.map fun p => (p.2.1, p.1), link, found, ?_, ?_, ?_⟩
      · refine perm.trans (.of_eq ?_)
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p hp => by simp [(all p hp).1]
      · rw [List.map_map]; rfl
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := all p hp
        exact ⟨le.valid this.2.1, this.2.2.1, le.atomAt? this.2.2.2.1, le.valid this.2.2.2.2⟩

end Log.Model
end PuddingDB
