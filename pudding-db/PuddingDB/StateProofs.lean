import PuddingDB.State

/-! Proofs that a commit makes exactly the requested changes, and that reading a version gives exactly what
it means. No step assumes that different things have different hashes. -/

namespace PuddingDB.Repo
open Merkle Log Log.Model

/-! ### Helpers -/

theorem distinct_nodup [BEq α] [LawfulBEq α] [Hashable α] {xs : List α} (h : distinct xs = true) : xs.Nodup := by
  have go : ∀ (xs : List α) (seen : Std.HashSet α), distinctFrom xs seen = true →
      xs.Nodup ∧ ∀ x ∈ xs, ¬ x ∈ seen := by
    intro xs
    induction xs with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro seen h
      simp only [distinctFrom, Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem] at h
      have ⟨nodup, unseen⟩ := ih _ h.2
      refine ⟨List.nodup_cons.mpr ⟨fun hx => unseen x hx (by simp), nodup⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact fun hs => unseen y hy (by simp [hs])
  exact (go xs ∅ h).1

theorem eq_of_nodup {f : α → β} : ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, nodup, a, b, ha, hb, eq => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact absurd (by rw [← ha, eq]; exact List.mem_map_of_mem hb) nodup.1
    · exact absurd (by rw [← hb, ← eq]; exact List.mem_map_of_mem ha) nodup.1
    · exact eq_of_nodup nodup.2 ha hb eq

theorem meets_require {s : Model} {layout : Layout} {ok : Bool} {message : String} :
    Meets (require (store layout) ok message) s fun _ t => t = s ∧ ok = true := by
  unfold require
  split
  · rename_i h; exact .pure fun _ => ⟨rfl, h⟩
  · exact .fail

/-! ### Trees whose entries mean something -/

abbrev Meaning (β : Type) := Model → Tree.Entry → β → Prop

/-- A tree for these entries, each with its meaning. No key is repeated. -/
structure TreeOf (P : Meaning β) (s : Model) (root : Option Stored) (xs : List (Tree.Entry × β)) : Prop where
  tree : Tree.Holds s Tree.levels root (xs.map Prod.fst)
  nodup : (xs.map fun x => x.1.key).Nodup
  each : ∀ x ∈ xs, P s x.1 x.2

def Stable (P : Meaning β) : Prop := ∀ s t e b, s.Le t → P s e b → P t e b

theorem TreeOf.mono {P : Meaning β} (stable : Stable P) {s t : Model} (le : s.Le t) {root : Option Stored}
    {xs : List (Tree.Entry × β)} (h : TreeOf P s root xs) : TreeOf P t root xs :=
  ⟨h.tree.mono le, h.nodup, fun x hx => stable _ _ _ _ le (h.each x hx)⟩

theorem TreeOf.empty (P : Meaning β) (s : Model) : TreeOf P s none [] :=
  ⟨by simp [Tree.Holds], by simp, by simp⟩

theorem TreeOf.find? {P : Meaning β} {s : Model} {layout : Layout} {root : Option Stored}
    {xs : List (Tree.Entry × β)} (h : TreeOf P s root xs) (key : Hash) :
    Reads (Tree.find? (store layout) root key) s fun
      | some e => e.key = key ∧ ∃ b, (e, b) ∈ xs
      | none => ∀ x ∈ xs, x.1.key ≠ key := by
  refine (Tree.reads_find? h.tree key).weaken fun r hr => ?_
  cases r with
  | some e =>
    obtain ⟨⟨_, b⟩, hx, rfl⟩ := List.mem_map.mp hr.1
    exact ⟨hr.2, b, hx⟩
  | none => exact fun x hx => hr x.1 (List.mem_map_of_mem hx)

/-- Read every entry, and something about each one. -/
theorem TreeOf.reads_each {P : Meaning β} {s : Model} {layout : Layout} {root : Option Stored}
    {xs : List (Tree.Entry × β)} (h : TreeOf P s root xs) {f : Tree.Entry → Run γ} {g : Tree.Entry × β → γ}
    (hf : ∀ x ∈ xs, Reads (f x.1) s (· = g x)) :
    Reads (do (← Tree.entries (store layout) root).mapM f) s fun ys => ys.Perm (xs.map g) := by
  refine .bind (Tree.reads_entries h.tree none) fun es he => ?_
  have perm : es.Perm (xs.map Prod.fst) := by
    rcases he with he | ⟨_, eq, _⟩
    · exact he
    · cases eq
  obtain ⟨order, orderPerm, rfl⟩ := perm_map perm rfl
  refine (Reads.mapM_map fun x hx => hf x (orderPerm.mem_iff.mp hx)).weaken fun ys hy => ?_
  subst hy
  exact orderPerm.map g

/-- Take out the entries with some keys, then put in new ones. -/
def replaced (gone : List Hash) (new old : List (Tree.Entry × β)) : List (Tree.Entry × β) :=
  old.filter (fun x => decide (x.1.key ∉ gone)) ++ new

theorem TreeOf.update {P : Meaning β} (stable : Stable P) {s : Model} {layout : Layout} {root : Option Stored}
    {xs new : List (Tree.Entry × β)} {gone : List Hash} (h : TreeOf P s root xs)
    (ok : ∀ x ∈ new, P s x.1 x.2 ∧ x.1.Ok s) (nodup : (new.map fun x => x.1.key).Nodup)
    (free : ∀ y ∈ new, y.1.key ∈ gone ∨ ∀ x ∈ xs, x.1.key ≠ y.1.key) :
    Meets (Tree.update (store layout) root gone (new.map Prod.fst)) s fun r t =>
      TreeOf P t r (replaced gone new xs) := by
  have same : Tree.edited gone (new.map Prod.fst) (xs.map Prod.fst) = (replaced gone new xs).map Prod.fst := by
    rw [Tree.edited_eq, replaced, List.map_append, List.filter_map]
    congr 2
    apply List.filter_congr
    intro x hx
    simp only [Function.comp, decide_eq_decide, List.map_map]
    constructor
    · exact And.left
    · refine fun h => ⟨h, fun added => ?_⟩
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp added
      rcases free y hy with gone' | other
      · exact h (by simpa [← eq] using gone')
      · exact other x hx eq.symm
  refine (Tree.meets_update h.tree ?_).weaken fun r t _ le hr => ⟨same ▸ hr, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (ok x hx).2
  · rw [replaced, List.map_append, List.nodup_append]
    refine ⟨(List.filter_sublist.map _).nodup h.nodup, nodup, ?_⟩
    intro a ha b hb eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have hx := List.mem_filter.mp hx
    rcases free y hy with gone' | other
    · exact absurd (eq ▸ gone') (by simpa using hx.2)
    · exact other x hx.1 eq
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact stable _ _ _ _ le (h.each x (List.mem_filter.mp hx).1)
    · exact stable _ _ _ _ le (ok x hx).1

/-! ### Members -/

structure IsMember (s : Model) (e : Tree.Entry) (v : Value) : Prop where
  edge : s.Valid e.edge
  edgeHash : e.edge.hash = Tree.memberHash
  atom : s.atomAt? e.edge.link = some Tree.memberAtom
  child : s.Valid e.child
  hash : e.child.hash = v.hash
  holds : s.Holds e.child.link v
  canonical : v.canonical = true
  key : e.key = Tree.hashKey v.hash

theorem IsMember.stable : Stable IsMember := fun _ _ _ _ le h =>
  ⟨le.valid h.edge, h.edgeHash, le.atomAt? h.atom, le.valid h.child, h.hash, h.holds.mono le, h.canonical, h.key⟩

theorem IsMember.ok {s : Model} {e : Tree.Entry} {v : Value} (h : IsMember s e v) : e.Ok s :=
  ⟨h.edge, h.child, _, h.atom, by decide, by simp [Tree.keyOf, Tree.memberAtom, h.key, h.hash]⟩

theorem hashKey_inj {a b : Hash} (h : Tree.hashKey a = Tree.hashKey b) : a = b := by
  simp only [Tree.hashKey, Nat.shiftLeft_eq] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h

/-- The tree holds exactly these members. -/
def HoldsMembers (s : Model) (root : Option Stored) (members : Value → Prop) : Prop :=
  ∃ xs, TreeOf IsMember s root xs ∧ ∀ v, members v ↔ ∃ e, (e, v) ∈ xs

theorem HoldsMembers.mono {s t : Model} (le : s.Le t) {root : Option Stored} {members : Value → Prop}
    (h : HoldsMembers s root members) : HoldsMembers t root members := by
  obtain ⟨xs, tree, iff⟩ := h
  exact ⟨xs, tree.mono IsMember.stable le, iff⟩

/-- What storing a list of values gives. -/
def StoredValues (t : Model) (pairs : List (Value × Stored)) : Prop :=
  ∀ p ∈ pairs, t.Valid p.2 ∧ p.2.hash = p.1.hash ∧ t.Holds p.2.link p.1

theorem StoredValues.mono {s t : Model} (le : s.Le t) {pairs : List (Value × Stored)}
    (h : StoredValues s pairs) : StoredValues t pairs := fun p hp =>
  ⟨le.valid (h p hp).1, (h p hp).2.1, (h p hp).2.2.mono le⟩

/-- A change removes and adds exactly what it says. It succeeds only if each removed value was a member
and no added value was. -/
theorem meets_applyChange {s : Model} {layout : Layout} {root : Option Stored} {members : Value → Prop}
    {c : Change} (h : HoldsMembers s root members) :
    Meets (applyChange (store layout) c root) s fun r t =>
      HoldsMembers t r (fun v => (members v ∧ ¬ v ∈ c.remove) ∨ v ∈ c.add) ∧
      (∀ v ∈ c.remove, members v) ∧ ∀ v ∈ c.add, ¬ members v := by
  obtain ⟨xs, tree, iff⟩ := h
  unfold applyChange
  refine .bind meets_require fun _ s' _ _ hc => ?_
  obtain ⟨rfl, canonical⟩ := hc
  rw [List.all_eq_true] at canonical
  refine .bind (Meets.mapM (post := fun (v : Value) (r : Stored) t => t.Valid r ∧ r.hash = v.hash ∧ t.Holds r.link v)
    (fun _ _ _ _ le h => ⟨le.valid h.1, h.2.1, h.2.2.mono le⟩)
    (fun v _ t _ _ => meets_putValue v none)) fun removed t1 good1 le1 hr => ?_
  obtain ⟨removedPairs, removeEq, rfl, removedOk⟩ := hr
  have tree1 := tree.mono IsMember.stable le1
  -- Each removed value is the object that was found, not just one with the same hash.
  refine .bind (Meets.forM (post := fun r => ∃ e v, (e, v) ∈ xs ∧ e.child = r) ?_) fun _ t2 _ _ hf => ?_
  · intro r _
    refine .bind (tree1.find? (Tree.hashKey r.hash)).meets fun found t _ _ hfound => ?_
    obtain ⟨rfl, hfound⟩ := hfound
    cases found with
    | none => exact .fail
    | some e =>
      refine meets_require.weaken fun _ u _ _ hu => ⟨hu.1, ?_⟩
      obtain ⟨_, v, hv⟩ := hfound
      exact ⟨e, v, hv, by simpa using hu.2⟩
  obtain ⟨rfl, found⟩ := hf
  have wasMember : ∀ p ∈ removedPairs, ∃ e, (e, p.1) ∈ xs := by
    intro p hp
    obtain ⟨e, v, hv, eq⟩ := found p.2 (List.mem_map_of_mem hp)
    have entry := tree1.each _ hv
    have cp : p.1.canonical = true := canonical _ (List.mem_append.mpr (.inr (removeEq ▸ List.mem_map_of_mem hp)))
    have := Holds.unique good1 (eq ▸ entry.holds) (removedOk p hp).2.2 entry.canonical cp
    exact ⟨e, this ▸ hv⟩
  refine .bind (Meets.mapM (post := fun (x : Value × Nat) (r : Stored) t => t.Valid r ∧ r.hash = x.1.hash ∧ t.Holds r.link x.1)
    (fun _ _ _ _ le h => ⟨le.valid h.1, h.2.1, h.2.2.mono le⟩)
    (fun x _ t _ _ => meets_putValue x.1 _)) fun added t3 _ le3 ha => ?_
  obtain ⟨addedPairs, addEq, rfl, addedOk⟩ := ha
  have addValues : c.add.toList = addedPairs.map fun p => p.1.1 := by
    have := congrArg (List.map Prod.fst) addEq
    rwa [List.zipIdx_map_fst, List.map_map] at this
  have tree3 := tree1.mono IsMember.stable le3
  refine .bind meets_require fun _ t4 _ _ hd => ?_
  obtain ⟨rfl, dist⟩ := hd
  have dist := distinct_nodup dist
  rw [List.map_append, List.nodup_append] at dist
  refine .bind (Meets.forM (post := fun a => ∀ x ∈ xs, x.1.key ≠ Tree.hashKey a.hash) ?_) fun _ t5 _ _ hn => ?_
  · intro a _
    refine .bind (tree3.find? (Tree.hashKey a.hash)).meets fun found t _ _ hfound => ?_
    obtain ⟨rfl, hfound⟩ := hfound
    refine meets_require.weaken fun _ u _ _ hu => ⟨hu.1, ?_⟩
    cases found with
    | none => exact hfound
    | some e => simp at hu
  obtain ⟨rfl, new⟩ := hn
  refine .bind meets_putAtom fun edge t6 _ le6 hedge => ?_
  have isMember : ∀ p ∈ addedPairs, IsMember t6 ⟨edge, p.2, Tree.hashKey p.2.hash⟩ p.1.1 := by
    intro p hp
    have ok := addedOk p hp
    refine ⟨hedge.1, hedge.2.1, hedge.2.2, le6.valid ok.1, ok.2.1, ok.2.2.mono le6, canonical _ ?_, by simp [ok.2.1]⟩
    exact List.mem_append.mpr (.inl (addValues ▸ List.mem_map_of_mem hp))
  have update := (tree3.mono IsMember.stable le6).update (layout := layout) IsMember.stable
    (new := addedPairs.map fun p => (⟨edge, p.2, Tree.hashKey p.2.hash⟩, p.1.1))
    (gone := (removedPairs.map Prod.snd).map (Tree.hashKey ·.hash)) ?_ ?_ ?_
  · simp only [List.map_map] at update ⊢
    refine update.weaken fun r t _ _ hr => ⟨⟨_, hr, fun v => ?_⟩, ?_, ?_⟩
    · simp only [replaced, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq, iff]
      constructor
      · rintro (⟨⟨e, he⟩, keep⟩ | hadd)
        · refine ⟨e, .inl ⟨he, ?_⟩⟩
          rintro ⟨p, hp, eq⟩
          -- The entry with this hash is the one for the removed value, so they are the same value.
          obtain ⟨e', he'⟩ := wasMember p hp
          have key := (tree.each _ he).key
          have key' := (tree.each _ he').key
          have same := eq_of_nodup tree.nodup he' he (by
            simp only at key key' ⊢
            rw [key', ← (removedOk p hp).2.1]
            exact eq)
          cases same
          exact keep (Array.mem_toList_iff.mp (removeEq ▸ List.mem_map_of_mem hp))
        · have := Array.mem_toList_iff.mpr hadd
          rw [addValues] at this
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
          exact ⟨_, .inr ⟨p, hp, rfl⟩⟩
      · rintro ⟨e, ⟨he, keep⟩ | ⟨p, hp, eq⟩⟩
        · refine .inl ⟨⟨e, he⟩, fun hv => keep ?_⟩
          have := Array.mem_toList_iff.mpr hv
          rw [removeEq] at this
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
          exact ⟨p, hp, by simp only [Function.comp]; rw [(removedOk p hp).2.1, (tree.each _ he).key]⟩
        · cases eq
          exact .inr (Array.mem_toList_iff.mp (addValues ▸ List.mem_map_of_mem hp))
    · intro v hv
      have := Array.mem_toList_iff.mpr hv
      rw [removeEq] at this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      exact (iff _).mpr (wasMember p hp)
    · intro v hv old
      have := Array.mem_toList_iff.mpr hv
      rw [addValues] at this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      obtain ⟨e, he⟩ := (iff _).mp old
      exact new p.2 (List.mem_map_of_mem hp) _ he (by rw [(tree.each _ he).key, (addedOk p hp).2.1])
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨isMember p hp, (isMember p hp).ok⟩
  · have : (addedPairs.map fun p => ((⟨edge, p.2, Tree.hashKey p.2.hash⟩ : Tree.Entry), p.1.1)).map (fun x => x.1.key) =
        ((addedPairs.map Prod.snd).map Stored.hash).map Tree.hashKey := by
      simp only [List.map_map]
      rfl
    rw [this]
    exact List.Pairwise.map Tree.hashKey (fun _ _ ne eq => ne (hashKey_inj eq)) dist.1
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    refine .inr fun x hx => ?_
    rw [(isMember p hp).key, ← (addedOk p hp).2.1]
    exact new p.2 (List.mem_map_of_mem hp) x hx

/-! ### Pointers -/

/-- A link holds a pointer's target, and its layout if it has one. -/
def HoldsTarget (s : Model) (link : Link) (target : Target) : Prop :=
  ∃ value, value.hash = target.value.hash ∧ s.Holds value.link target.value ∧
    match target.layout with
    | none => s.HoldsFields link [(info "target", value)]
    | some layout => ∃ stored, stored.hash = layout.hash ∧ s.Holds stored.link layout ∧
        s.HoldsFields link [(info "layout", stored), (info "target", value)]

theorem HoldsTarget.mono {s t : Model} (le : s.Le t) {link : Link} {target : Target}
    (h : HoldsTarget s link target) : HoldsTarget t link target := by
  obtain ⟨value, hash, holds, rest⟩ := h
  refine ⟨value, hash, holds.mono le, ?_⟩
  split at rest
  · exact rest.mono le
  · obtain ⟨stored, hash', holds', fields⟩ := rest
    exact ⟨stored, hash', holds'.mono le, fields.mono le⟩

theorem info_beq (a b : String) : (info a == info b) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [info]

theorem target_lookup {found : Fields} {value : Stored} (perm : found.Perm [(info "target", value)]) :
    found.lookup (info "target") = some value ∧ found.lookup (info "layout") = none := by
  have := List.perm_singleton.mp perm
  subst this
  simp [List.lookup, info_beq]

theorem layout_lookup {found : Fields} {value layout : Stored}
    (perm : found.Perm [(info "layout", layout), (info "target", value)]) :
    found.lookup (info "target") = some value ∧ found.lookup (info "layout") = some layout := by
  have nodup : (([(info "layout", layout), (info "target", value)] : Fields).map Prod.fst).Nodup := by
    simp [info]
  rw [lookup_perm nodup perm, lookup_perm nodup perm]
  simp [List.lookup, info_beq]

theorem reads_readTarget {s : Model} {layout : Layout} (good : s.Good) {link : Link} {target : Target}
    (h : HoldsTarget s link target) (canonical : target.canonical = true) :
    Reads (readTarget (store layout) link) s (· = target) := by
  obtain ⟨value, _, holds, rest⟩ := h
  simp only [Target.canonical, Bool.and_eq_true] at canonical
  obtain ⟨v, l⟩ := target
  cases l with
  | none =>
    refine .bind (reads_readFields rest) fun found perm => ?_
    simp only [target_lookup perm]
    refine .bind (reads_getValue good holds canonical.1) fun a ha => .pure ?_
    rw [ha]
  | some l =>
    obtain ⟨stored, _, holds', fields⟩ := rest
    refine .bind (reads_readFields fields) fun found perm => ?_
    simp only [layout_lookup perm]
    refine .bind (reads_getValue good holds canonical.1) fun a ha => ?_
    refine .bind (reads_getValue good holds' (by simpa using canonical.2)) fun b hb => .pure ?_
    rw [ha, hb]

theorem reads_targetObject {s : Model} {layout : Layout} {link : Link} {target : Target}
    (h : HoldsTarget s link target) : Reads (targetObject (store layout) link) s fun r =>
      r.hash = target.value.hash ∧ s.Holds r.link target.value := by
  obtain ⟨value, hash, holds, rest⟩ := h
  obtain ⟨v, l⟩ := target
  cases l with
  | none =>
    refine .bind (reads_readFields rest) fun found perm => ?_
    simp only [target_lookup perm]
    exact .pure ⟨hash, holds⟩
  | some l =>
    obtain ⟨stored, _, _, fields⟩ := rest
    refine .bind (reads_readFields fields) fun found perm => ?_
    simp only [layout_lookup perm]
    exact .pure ⟨hash, holds⟩

theorem meets_putTarget {s : Model} {layout : Layout} (target : Target) (older : Option Link) :
    Meets (putTarget (store layout) target older) s fun r t => t.Valid r ∧ HoldsTarget t r.link target := by
  obtain ⟨v, l⟩ := target
  unfold putTarget
  refine .bind meets_olderNode fun base t _ _ same => ?_
  subst same
  refine .bind meets_putAtom fun edge t1 _ _ _ => ?_
  refine .bind (meets_putValue v _) fun value t2 _ _ hv => ?_
  cases l with
  | none =>
    refine (meets_putFields ?_).weaken fun r u _ le h => ?_
    · simp [hv.1]
    · exact ⟨h.1, value, hv.2.1, hv.2.2.mono le, h.2⟩
  | some l =>
    refine .bind meets_putAtom fun edge t3 _ le3 _ => ?_
    refine .bind (meets_putValue l _) fun stored t4 _ le4 hl => ?_
    refine (meets_putFields ?_).weaken fun r u _ le h => ?_
    · simp [hl.1, (le3.trans le4).valid hv.1]
    · exact ⟨h.1, value, hv.2.1, hv.2.2.mono ((le3.trans le4).trans le), stored, hl.2.1, hl.2.2.mono le, h.2⟩

structure IsPointer (s : Model) (e : Tree.Entry) (p : String × Target) : Prop where
  edge : s.Valid e.edge
  edgeHash : e.edge.hash = atomHash ⟨.pointer, p.1⟩
  notMember : e.edge.hash ≠ Tree.memberHash
  atom : s.atomAt? e.edge.link = some ⟨.pointer, p.1⟩
  child : s.Valid e.child
  holds : HoldsTarget s e.child.link p.2
  canonical : p.2.canonical = true
  key : e.key = Tree.nameKey p.1
  valid : Tree.validName p.1 = true

theorem IsPointer.stable : Stable IsPointer := fun _ _ _ _ le h =>
  ⟨le.valid h.edge, h.edgeHash, h.notMember, le.atomAt? h.atom, le.valid h.child, h.holds.mono le, h.canonical, h.key, h.valid⟩

theorem IsPointer.ok {s : Model} {e : Tree.Entry} {p : String × Target} (h : IsPointer s e p) : e.Ok s :=
  ⟨h.edge, h.child, _, h.atom, by simp, by simp [Tree.keyOf, h.key]⟩

/-- The tree holds exactly these pointers. -/
def HoldsPointers (s : Model) (root : Option Stored) (pointer : String → Option Target) : Prop :=
  ∃ xs, TreeOf IsPointer s root xs ∧ ∀ name target, pointer name = some target ↔ ∃ e, (e, name, target) ∈ xs

theorem HoldsPointers.mono {s t : Model} (le : s.Le t) {root : Option Stored} {pointer : String → Option Target}
    (h : HoldsPointers s root pointer) : HoldsPointers t root pointer := by
  obtain ⟨xs, tree, iff⟩ := h
  exact ⟨xs, tree.mono IsPointer.stable le, iff⟩

/-- What one move needs and gives. -/
structure Moved (s : Model) (xs : List (Tree.Entry × String × Target)) (m : Move) (r : Stored × Option Stored) : Prop where
  edge : s.Valid r.1
  hash : r.1.hash = atomHash ⟨.pointer, m.name⟩
  notMember : r.1.hash ≠ Tree.memberHash
  atom : s.atomAt? r.1.link = some ⟨.pointer, m.name⟩
  /-- If another name had this key, the move would have failed. -/
  name : ∀ x ∈ xs, x.1.key = Tree.nameKey m.name → x.2.1 = m.name
  valid : Tree.validName m.name = true
  target : match m.target, r.2 with
    | none, none => ∃ x ∈ xs, x.2.1 = m.name
    | some target, some child => s.Valid child ∧ HoldsTarget s child.link target ∧ target.canonical = true
    | _, _ => False

theorem Moved.mono {s t : Model} (le : s.Le t) {xs : List (Tree.Entry × String × Target)} {m : Move}
    {r : Stored × Option Stored} (h : Moved s xs m r) : Moved t xs m r := by
  refine ⟨le.valid h.edge, h.hash, h.notMember, le.atomAt? h.atom, h.name, h.valid, ?_⟩
  have := h.target
  split at this
  · exact this
  · exact ⟨le.valid this.1, this.2.1.mono le, this.2.2⟩
  · exact this.elim

theorem meets_applyMove {s : Model} {layout : Layout} {root : Option Stored}
    {xs : List (Tree.Entry × String × Target)} {m : Move} (tree : TreeOf IsPointer s root xs) :
    Meets (applyMove (store layout) root m) s fun r t => Moved t xs m r := by
  unfold applyMove
  refine .bind meets_require fun _ t0 _ _ hv => ?_
  obtain ⟨rfl, validName⟩ := hv
  refine .bind meets_putAtom fun edge t1 _ le1 hedge => ?_
  have tree1 := tree.mono IsPointer.stable le1
  refine .bind meets_require fun _ t2 _ _ hn => ?_
  obtain ⟨rfl, notMember⟩ := hn
  refine .bind (tree1.find? (Tree.nameKey m.name)).meets fun old t3 _ _ hold => ?_
  obtain ⟨rfl, hold⟩ := hold
  refine .bind meets_require fun _ t4 _ _ hs => ?_
  obtain ⟨rfl, same⟩ := hs
  have name : ∀ x ∈ xs, x.1.key = Tree.nameKey m.name → x.2.1 = m.name := by
    intro x hx key
    cases old with
    | none => exact absurd key (hold x hx)
    | some e =>
      obtain ⟨key', p, hp⟩ := hold
      have eq : (e, p) = x := eq_of_nodup tree.nodup hp hx (key'.trans key.symm)
      subst eq
      have same : e.edge = edge := by simpa using same
      have atom := (tree1.each _ hp).atom
      rw [same, hedge.2.2] at atom
      simpa using atom.symm
  have notMember : edge.hash ≠ Tree.memberHash := by simpa using notMember
  split
  · rename_i none
    refine .bind meets_require fun _ t5 _ _ hp => .pure fun _ => ?_
    obtain ⟨rfl, present⟩ := hp
    refine ⟨hedge.1, hedge.2.1, notMember, hedge.2.2, name, validName, ?_⟩
    simp only [none]
    cases old with
    | none => simp at present
    | some e =>
      obtain ⟨key, p, hp⟩ := hold
      exact ⟨_, hp, name _ hp key⟩
  · rename_i target some
    refine .bind meets_require fun _ t5 _ _ hc => ?_
    obtain ⟨rfl, canonical⟩ := hc
    refine .bind (meets_putTarget target _) fun child t6 _ le6 hchild => .pure fun _ => ?_
    refine ⟨le6.valid hedge.1, hedge.2.1, notMember, le6.atomAt? hedge.2.2, name, validName, ?_⟩
    simp only [some]
    exact ⟨hchild.1, hchild.2, canonical⟩

/-- Names with different hashes are different. This holds for any function, and stating it that way keeps
the kernel from calculating SHA-256 when it checks the proof. -/
theorem names_nodup {f : String → Hash} {pairs : List (Move × Stored × Option Stored)}
    (h : ∀ p ∈ pairs, p.2.1.hash = f p.1.name)
    (nodup : (pairs.map ((fun r : Stored × Option Stored => r.1.hash) ∘ Prod.snd)).Nodup) :
    ((pairs.map Prod.fst).map Move.name).Nodup := by
  have same : pairs.map ((fun r : Stored × Option Stored => r.1.hash) ∘ Prod.snd) =
      ((pairs.map Prod.fst).map Move.name).map f := by
    simp only [List.map_map]
    exact List.map_congr_left h
  rw [same] at nodup
  exact (List.pairwise_map.mp nodup).imp fun different eq => different (by rw [eq])

/-- What a scope's pointers should be after some moves. -/
def movedTo (old : String → Option Target) (moves : List Move) (name : String) : Option Target :=
  match moves.find? fun m => m.name == name with
  | some m => m.target
  | none => old name

/-- Moves change exactly the pointers that they name. They succeed only if no name is repeated and each
deleted pointer existed. -/
theorem meets_applyMoves {s : Model} {layout : Layout} {root : Option Stored}
    {pointer : String → Option Target} {moves : List Move} (h : HoldsPointers s root pointer) :
    Meets (applyMoves (store layout) moves root) s fun r t =>
      HoldsPointers t r (movedTo pointer moves) ∧ (moves.map Move.name).Nodup ∧
      ∀ m ∈ moves, m.target = none → (pointer m.name).isSome := by
  obtain ⟨xs, tree, iff⟩ := h
  unfold applyMoves
  refine .bind (Meets.mapM (post := fun m r t => Moved t xs m r) (fun _ _ _ _ le h => h.mono le)
    (fun m _ t _ le => meets_applyMove (tree.mono IsPointer.stable le))) fun moved t1 _ le1 hm => ?_
  obtain ⟨pairs, rfl, rfl, all⟩ := hm
  refine .bind meets_require fun _ t2 _ _ hd => ?_
  obtain ⟨rfl, checked⟩ := hd
  have dist := distinct_nodup checked
  rw [List.map_map] at dist
  clear checked
  have names : ((pairs.map Prod.fst).map Move.name).Nodup :=
    names_nodup (f := fun n => atomHash ⟨.pointer, n⟩) (fun p hp => (all p hp).hash) dist
  refine .bind meets_require fun _ t2 _ _ hk => ?_
  obtain ⟨rfl, keysChecked⟩ := hk
  have keysDist := distinct_nodup keysChecked
  rw [List.map_map] at keysDist
  clear keysChecked
  let new : List (Tree.Entry × String × Target) := pairs.filterMap fun p =>
    match p.2.2, p.1.target with
    | some child, some target => some (⟨p.2.1, child, Tree.nameKey p.1.name⟩, p.1.name, target)
    | _, _ => none
  have mem_new : ∀ x, x ∈ new ↔ ∃ p ∈ pairs, ∃ child target, p.2.2 = some child ∧ p.1.target = some target ∧
      x = (⟨p.2.1, child, Tree.nameKey p.1.name⟩, p.1.name, target) := by
    intro x
    simp only [new, List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, eq⟩
      split at eq
      · rename_i child target hc ht
        exact ⟨p, hp, child, target, hc, ht, by simpa using eq.symm⟩
      · contradiction
    · rintro ⟨p, hp, child, target, hc, ht, rfl⟩
      exact ⟨p, hp, by simp [hc, ht]⟩
  have newEntries : ((pairs.map Prod.fst).zip (pairs.map Prod.snd)).filterMap
      (fun (x : Move × Stored × Option Stored) => x.2.2.map fun child => (⟨x.2.1, child, Tree.nameKey x.1.name⟩ : Tree.Entry)) =
      new.map Prod.fst := by
    have zip : (pairs.map Prod.fst).zip (pairs.map Prod.snd) = pairs := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    rw [zip, List.map_filterMap]
    apply Tree.filterMap_congr'
    intro p hp
    have := (all p hp).target
    cases h1 : p.1.target <;> cases h2 : p.2.2 <;> simp_all
  have isPointer : ∀ x ∈ new, IsPointer t2 x.1 x.2 := by
    intro x hx
    obtain ⟨p, hp, child, target, hc, ht, rfl⟩ := (mem_new x).mp hx
    have m := all p hp
    have rest := m.target
    simp only [hc, ht] at rest
    exact ⟨m.edge, m.hash, m.notMember, m.atom, rest.1, rest.2.1, rest.2.2, rfl, m.valid⟩
  have newKeys : (new.map fun x => x.1.key).Nodup := by
    have sub : (new.map fun x => x.1.key).Sublist
        (pairs.map ((fun m : Move => Tree.nameKey m.name) ∘ Prod.fst)) := by
      clear isPointer newEntries mem_new
      simp only [new]
      clear new dist names all keysDist
      induction pairs with
      | nil => simp
      | cons p pairs ih =>
        rw [List.filterMap_cons, List.map_cons]
        split
        · exact ih.cons _
        · rename_i b hb
          split at hb
          · cases hb
            exact ih.cons_cons _
          · contradiction
    exact sub.nodup keysDist
  rw [List.map_map, newEntries]
  refine ((tree.mono IsPointer.stable le1).update IsPointer.stable
    (fun x hx => ⟨isPointer x hx, (isPointer x hx).ok⟩) newKeys ?_).weaken fun r t _ _ hr =>
      ⟨⟨_, hr, fun name target => ?_⟩, names, ?_⟩
  · intro y hy
    obtain ⟨p, hp, child, target, hc, ht, rfl⟩ := (mem_new y).mp hy
    refine .inl ?_
    rw [(isPointer _ hy).key]
    exact List.mem_map_of_mem (f := (fun m : Move => Tree.nameKey m.name) ∘ Prod.fst) hp
  · simp only [replaced, List.mem_append, List.mem_filter, decide_eq_true_eq]
    unfold movedTo
    split
    · rename_i m hm
      have isName : m.name = name := by simpa using List.find?_some hm
      have hm := List.mem_of_find?_eq_some hm
      constructor
      · intro ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        have rest := (all p hp).target
        rw [ht] at rest
        cases hc : p.2.2 with
        | none => simp [hc] at rest
        | some child => exact ⟨⟨p.2.1, child, Tree.nameKey p.1.name⟩, .inr ((mem_new _).mpr ⟨p, hp, child, target, hc, ht, by rw [isName]⟩)⟩
      · rintro ⟨e, ⟨he, keep⟩ | he⟩
        · refine absurd ?_ keep
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          have key : e.key = Tree.nameKey name := (tree.each _ he).key
          rw [key, ← isName]
          exact List.mem_map_of_mem (f := (fun m : Move => Tree.nameKey m.name) ∘ Prod.fst) hp
        · obtain ⟨p, hp, child, t, _, ht, eq⟩ := (mem_new _).mp he
          simp only [Prod.mk.injEq] at eq
          obtain ⟨_, hname, rfl⟩ := eq
          have := eq_of_nodup names hm (List.mem_map_of_mem hp) (isName.trans hname)
          rw [this, ht]
    · rename_i unnamed
      have unnamed : ∀ p ∈ pairs, p.1.name ≠ name := by
        intro p hp
        simpa using List.find?_eq_none.mp unnamed p.1 (List.mem_map_of_mem hp)
      rw [iff]
      constructor
      · rintro ⟨e, he⟩
        refine ⟨e, .inl ⟨he, fun gone => ?_⟩⟩
        obtain ⟨p, hp, eq⟩ := List.mem_map.mp gone
        exact unnamed p hp ((all p hp).name _ he eq.symm).symm
      · rintro ⟨e, ⟨he, _⟩ | he⟩
        · exact ⟨e, he⟩
        · obtain ⟨p, hp, child, t, _, _, eq⟩ := (mem_new _).mp he
          simp only [Prod.mk.injEq] at eq
          exact absurd eq.2.1.symm (unnamed p hp)
  · intro m hm none
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := (all p hp).target
    rw [none] at this
    split at this
    · obtain ⟨⟨e, n, t⟩, hx, rfl⟩ := this
      rw [Option.isSome_iff_exists]
      exact ⟨t, (iff _ _).mpr ⟨e, hx⟩⟩
    · rename_i h _; cases h
    · exact this.elim

/-! ### States -/

/-- What the tree in one slot of a state must hold. -/
def HoldsSlot (s : Model) (st : State) (slot : Atom) (root : Option Stored) : Prop :=
  match slot.kind with
  | .members => HoldsMembers s root (st.members slot.text)
  | .pointers => HoldsPointers s root (st.pointer slot.text)
  | _ => root = none

theorem HoldsSlot.mono {s t : Model} (le : s.Le t) {st : State} {slot : Atom} {root : Option Stored}
    (h : HoldsSlot s st slot root) : HoldsSlot t st slot root := by
  unfold HoldsSlot at *
  split at h
  · exact HoldsMembers.mono le h
  · exact HoldsPointers.mono le h
  · exact h

theorem HoldsSlot.valid {s : Model} {st : State} {slot : Atom} {root : Stored}
    (h : HoldsSlot s st slot (some root)) : s.Valid root := by
  unfold HoldsSlot at h
  split at h
  · obtain ⟨_, tree, _⟩ := h; exact tree.tree.valid
  · obtain ⟨_, tree, _⟩ := h; exact tree.tree.valid
  · cases h

theorem HoldsSlot.empty (s : Model) (slot : Atom) : HoldsSlot s .empty slot none := by
  unfold HoldsSlot
  split
  · exact ⟨[], .empty _ _, by simp [State.empty]⟩
  · exact ⟨[], .empty _ _, by simp [State.empty]⟩
  · rfl

/-- The stored state means exactly this: every scope's members and pointers, and nothing else. -/
def HoldsState (s : Model) (link : Link) (st : State) : Prop :=
  ∃ fields, s.HoldsFields link fields ∧ (fields.map Prod.fst).Nodup ∧
    ∀ slot, HoldsSlot s st slot (fields.lookup slot)

theorem HoldsState.mono {s t : Model} (le : s.Le t) {link : Link} {st : State} (h : HoldsState s link st) :
    HoldsState t link st := by
  obtain ⟨fields, holds, nodup, slots⟩ := h
  exact ⟨fields, holds.mono le, nodup, fun slot => (slots slot).mono le⟩

/-- The version that a commit starts from. Before the first commit, it is empty. -/
def HoldsHead (s : Model) (head : Option Commit) (st : State) : Prop :=
  match head with
  | none => st = .empty
  | some c => s.Valid ⟨c.link, c.hash⟩ ∧ HoldsState s c.state.link st

theorem HoldsHead.mono {s t : Model} (le : s.Le t) {head : Option Commit} {st : State} (h : HoldsHead s head st) :
    HoldsHead t head st := by
  unfold HoldsHead at *
  split at h
  · exact h
  · exact ⟨le.valid h.1, h.2.mono le⟩

/-! ### Reading a state -/

section Reading
variable {s : Model} {layout : Layout} {state : Stored} {st : State}

theorem reads_root? (h : HoldsState s state.link st) (slot : Atom) :
    Reads (root? (store layout) state slot) s fun root => HoldsSlot s st slot root := by
  obtain ⟨fields, holds, nodup, slots⟩ := h
  refine .bind (reads_readFields holds) fun found perm => .pure ?_
  rw [lookup_perm nodup perm]
  exact slots slot

theorem TreeOf.values_nodup {root : Option Stored} {xs : List (Tree.Entry × Value)}
    (h : TreeOf IsMember s root xs) : (xs.map Prod.snd).Nodup := by
  have : xs.map (fun x => x.1.key) = (xs.map Prod.snd).map (Tree.hashKey ∘ Value.hash) := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => (h.each x hx).key
  have nodup := h.nodup
  rw [this] at nodup
  exact (List.pairwise_map.mp nodup).imp fun different eq => different (by simp [eq])

theorem TreeOf.names_nodup {root : Option Stored} {xs : List (Tree.Entry × String × Target)}
    (h : TreeOf IsPointer s root xs) : (xs.map fun x => x.2.1).Nodup := by
  have general : ∀ f : String → Hash, (∀ x ∈ xs, x.1.key = f x.2.1) → (xs.map fun x => x.2.1).Nodup := by
    intro f hf
    have same : xs.map (fun x => x.1.key) = (xs.map fun x => x.2.1).map f := by
      rw [List.map_map]
      exact List.map_congr_left hf
    have nodup := h.nodup
    rw [same] at nodup
    exact (List.pairwise_map.mp nodup).imp fun different eq => different (by rw [eq])
  exact general Tree.nameKey fun x hx => (h.each x hx).key

/-- Reading a scope's members gives each one exactly once, and nothing else. -/
theorem reads_members (good : s.Good) (h : HoldsState s state.link st) (scope : String) :
    Reads (readMembers (store layout) state scope) s fun vs => vs.Nodup ∧ ∀ v, v ∈ vs ↔ st.members scope v := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  refine (tree.reads_each (g := Prod.snd) fun x hx =>
    reads_getValue good (tree.each x hx).holds (tree.each x hx).canonical).weaken fun vs perm => ?_
  refine ⟨perm.nodup_iff.mpr tree.values_nodup, fun v => ?_⟩
  rw [perm.mem_iff]
  refine Iff.trans ?_ (iff v).symm
  simp

theorem reads_hasMember (h : HoldsState s state.link st) (scope : String) (hash : Hash) :
    Reads (hasMember (store layout) state scope hash) s fun b =>
      b = true ↔ ∃ v, st.members scope v ∧ v.hash = hash := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  refine .bind (tree.find? (Tree.hashKey hash)) fun found hf => .pure ?_
  cases found with
  | some e =>
    obtain ⟨key, v, hv⟩ := hf
    simp only [Option.isSome_some, true_iff]
    exact ⟨v, (iff v).mpr ⟨e, hv⟩, hashKey_inj ((tree.each _ hv).key.symm.trans key)⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨v, hv, eq⟩
    obtain ⟨e, he⟩ := (iff v).mp hv
    exact hf _ he ((tree.each _ he).key.trans (congrArg Tree.hashKey eq))

theorem reads_findPointer (h : HoldsState s state.link st) (scope name : String) :
    Reads (findPointer (store layout) state scope name) s fun
      | some e => ∃ target, st.pointer scope name = some target ∧ IsPointer s e (name, target)
      | none => st.pointer scope name = none := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  have iff : ∀ name target, st.pointer scope name = some target ↔ ∃ e, (e, name, target) ∈ xs := iff
  refine .bind (tree.find? _) fun found hf => ?_
  cases found with
  | none =>
    refine .pure ?_
    simp only
    cases hp : st.pointer scope name with
    | none => rfl
    | some target =>
      obtain ⟨e, he⟩ := (iff _ _).mp hp
      exact absurd (tree.each _ he).key (hf _ he)
  | some e =>
    obtain ⟨key, ⟨other, target⟩, he⟩ := hf
    refine .bind (reads_atom? (tree.each _ he).atom) fun a ha => .pure ?_
    subst ha
    by_cases same : other = name
    · subst same
      simp only [↓reduceIte]
      exact ⟨target, (iff _ _).mpr ⟨e, he⟩, tree.each _ he⟩
    · -- Another name has this name's hash, so this name cannot be in the tree.
      have ne : ¬ (some (⟨.pointer, other⟩ : Atom) = some ⟨.pointer, name⟩) := by simpa using same
      simp only [ne, ↓reduceIte]
      cases hp : st.pointer scope name with
      | none => rfl
      | some t =>
        obtain ⟨e', he'⟩ := (iff _ _).mp hp
        have := eq_of_nodup tree.nodup he he' (key.trans (tree.each _ he').key.symm)
        cases this
        exact absurd rfl same

/-- Reading a pointer gives exactly its target and layout, or nothing if there is no such pointer. -/
theorem reads_pointer (good : s.Good) (h : HoldsState s state.link st) (scope name : String) :
    Reads (readPointer (store layout) state scope name) s (· = st.pointer scope name) := by
  refine .bind (reads_findPointer h scope name) fun found hf => ?_
  cases found with
  | none => exact .pure hf.symm
  | some e =>
    obtain ⟨target, eq, pointer⟩ := hf
    refine .bind (reads_readTarget good pointer.holds pointer.canonical) fun t ht => .pure ?_
    rw [ht, eq]

/-- Reading a scope's pointers gives each one exactly once, and nothing else. -/
theorem reads_pointers (good : s.Good) (h : HoldsState s state.link st) (scope : String) :
    Reads (readPointers (store layout) state scope) s fun ps =>
      (ps.map Prod.fst).Nodup ∧ ∀ name target, (name, target) ∈ ps ↔ st.pointer scope name = some target := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  refine (tree.reads_each (g := Prod.snd) fun x hx => ?_).weaken fun ps perm => ?_
  · refine .bind (reads_atom? (tree.each x hx).atom) fun a ha => ?_
    subst ha
    refine .bind (reads_readTarget good (tree.each x hx).holds (tree.each x hx).canonical) fun t ht => .pure ?_
    rw [ht]
  · refine ⟨(perm.map Prod.fst).nodup_iff.mpr ?_, fun name target => ?_⟩
    · rw [List.map_map]; exact tree.names_nodup
    · rw [perm.mem_iff]
      refine Iff.trans ?_ (iff name target).symm
      simp

/-- A pointer's key starts with a prefix's digits exactly when its name starts with the prefix. -/
theorem IsPointer.prefixed {s : Model} {e : Tree.Entry} {p : String × Target} (h : IsPointer s e p) {pre : String}
    (valid : Tree.validName pre = true) :
    Tree.prefixed Tree.levels (NameKey.nameDigits pre) e.key = true ↔ pre.toUTF8.toList <+: p.1.toUTF8.toList := by
  have v := h.valid
  simp only [Tree.validName, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at v valid
  rw [Tree.prefixed_eq, h.key, Tree.nameKey]
  refine NameKey.prefixed_key ?_ valid.2
  rw [NameKey.nameDigits_length]
  simp only [Tree.levels]
  omega

/-- Listing the pointers under a valid prefix gives each pointer whose name starts with it exactly once,
and nothing else. -/
theorem reads_pointersUnder (good : s.Good) (h : HoldsState s state.link st) (scope pre : String)
    (valid : Tree.validName pre = true) :
    Reads (readPointersUnder (store layout) state scope pre) s fun ps =>
      (ps.map Prod.fst).Nodup ∧ ∀ name target, (name, target) ∈ ps ↔
        st.pointer scope name = some target ∧ pre.toUTF8.toList <+: name.toUTF8.toList := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  have iff : ∀ name target, st.pointer scope name = some target ↔ ∃ e, (e, name, target) ∈ xs := iff
  let keep := fun (x : Tree.Entry × String × Target) => Tree.prefixed Tree.levels (NameKey.nameDigits pre) x.1.key
  refine .bind (Tree.reads_under tree.tree (NameKey.nameDigits pre)) fun es he => ?_
  have perm : es.Perm ((xs.filter keep).map Prod.fst) := by
    rw [List.filter_map] at he
    exact he
  obtain ⟨order, orderPerm, rfl⟩ := perm_map perm rfl
  have inXs : ∀ x ∈ order, x ∈ xs := fun x hx => (List.mem_filter.mp (orderPerm.mem_iff.mp hx)).1
  refine (Reads.mapM_map (g := Prod.snd) fun x hx => ?_).weaken fun ps hps => ?_
  · have each := tree.each x (inXs x hx)
    refine .bind (reads_atom? each.atom) fun a ha => ?_
    subst ha
    refine .bind (reads_readTarget good each.holds each.canonical) fun t ht => .pure ?_
    rw [ht]
  · subst hps
    refine ⟨?_, fun name target => ?_⟩
    · rw [List.map_map]
      have := (orderPerm.map fun x => x.2.1).nodup_iff.mpr ((List.filter_sublist.map _).nodup tree.names_nodup)
      exact this
    · rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, eq⟩
        have mem := orderPerm.mem_iff.mp hx
        obtain ⟨inx, kept⟩ := List.mem_filter.mp mem
        obtain ⟨e, n, t⟩ := x
        simp only at eq
        cases eq
        exact ⟨(iff name target).mpr ⟨e, inx⟩, ((tree.each _ inx).prefixed valid).mp kept⟩
      · rintro ⟨has, starts⟩
        obtain ⟨e, he⟩ := (iff name target).mp has
        refine ⟨(e, name, target), orderPerm.mem_iff.mpr (List.mem_filter.mpr ⟨he, ?_⟩), rfl⟩
        exact ((tree.each _ he).prefixed valid).mpr starts

/-- An object of a scope is a member, or what a pointer refers to. Layouts are not objects. -/
def State.object (st : State) (scope : String) (v : Value) : Prop :=
  st.members scope v ∨ ∃ name target, st.pointer scope name = some target ∧ target.value = v

/-- A scope's stored objects are exactly its members and the values its pointers refer to. -/
theorem reads_objects (h : HoldsState s state.link st) (scope : String) :
    Reads (readObjects (store layout) state scope) s fun found =>
      (∀ r ∈ found, ∃ v, st.object scope v ∧ r.hash = v.hash ∧ s.Holds r.link v) ∧
      ∀ v, st.object scope v → ∃ r ∈ found, r.hash = v.hash ∧ s.Holds r.link v := by
  refine .bind (reads_root? h _) fun root hroot => ?_
  obtain ⟨xs, tree, iff⟩ := hroot
  refine .bind (Tree.reads_entries tree.tree none) fun es he => ?_
  have membersPerm : es.Perm (xs.map Prod.fst) := by
    rcases he with he | ⟨_, eq, _⟩
    · exact he
    · cases eq
  refine .bind (reads_root? h _) fun root' hroot' => ?_
  obtain ⟨ys, tree', iff'⟩ := hroot'
  have iff' : ∀ name target, st.pointer scope name = some target ↔ ∃ e, (e, name, target) ∈ ys := iff'
  have iff : ∀ v, st.members scope v ↔ ∃ e, (e, v) ∈ xs := iff
  refine .bind (Tree.reads_entries tree'.tree none) fun es' he' => ?_
  have pointersPerm : es'.Perm (ys.map Prod.fst) := by
    rcases he' with he | ⟨_, eq, _⟩
    · exact he
    · cases eq
  have targets : ∀ ps : List (Tree.Entry × String × Target), (∀ y ∈ ps, y ∈ ys) →
      Reads ((ps.map Prod.fst).mapM fun e => targetObject (store layout) e.child.link) s fun found =>
        (∀ r ∈ found, ∃ y ∈ ps, r.hash = y.2.2.value.hash ∧ s.Holds r.link y.2.2.value) ∧
        ∀ y ∈ ps, ∃ r ∈ found, r.hash = y.2.2.value.hash ∧ s.Holds r.link y.2.2.value := by
    intro ps
    induction ps with
    | nil => intro _; exact .pure (by simp)
    | cons y ps ih =>
      intro sub
      rw [List.map_cons, List.mapM_cons]
      refine .bind (reads_targetObject (tree'.each y (sub y (by simp))).holds) fun r hr => ?_
      refine .bind (ih fun z hz => sub z (by simp [hz])) fun rs hrs => .pure ?_
      constructor
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨y, by simp, hr⟩
        · obtain ⟨z, hz, eq⟩ := hrs.1 r' hr'
          exact ⟨z, by simp [hz], eq⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨r, by simp, hr⟩
        · obtain ⟨r', hr', eq⟩ := hrs.2 z hz
          exact ⟨r', by simp [hr'], eq⟩
  obtain ⟨order, orderPerm, rfl⟩ := perm_map pointersPerm rfl
  refine .bind (targets order fun y hy => orderPerm.mem_iff.mp hy) fun rs hrs => .pure ⟨?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨⟨e, v⟩, hx, rfl⟩ := List.mem_map.mp (membersPerm.mem_iff.mp he)
      exact ⟨v, .inl ((iff v).mpr ⟨e, hx⟩), (tree.each _ hx).hash, (tree.each _ hx).holds⟩
    · obtain ⟨⟨e, name, target⟩, hy, eq⟩ := hrs.1 r hr
      exact ⟨_, .inr ⟨name, target, (iff' _ _).mpr ⟨e, orderPerm.mem_iff.mp hy⟩, rfl⟩, eq⟩
  · rintro v (hv | ⟨name, target, hp, rfl⟩)
    · obtain ⟨e, he⟩ := (iff v).mp hv
      refine ⟨e.child, List.mem_append.mpr (.inl ?_), (tree.each _ he).hash, (tree.each _ he).holds⟩
      exact List.mem_map_of_mem (membersPerm.mem_iff.mpr (List.mem_map_of_mem he))
    · obtain ⟨e, he⟩ := (iff' _ _).mp hp
      obtain ⟨r, hr, eq⟩ := hrs.2 _ (orderPerm.mem_iff.mpr he)
      exact ⟨r, List.mem_append.mpr (.inr hr), eq⟩

end Reading

/-! ### Commits -/

theorem byScope_get (moves : List Move) (scope : String) :
    (byScope moves)[scope]?.getD [] = moves.filter (·.scope == scope) := by
  induction moves with
  | nil => simp [byScope]
  | cons m moves ih =>
    have step : byScope (m :: moves) = (byScope moves).alter m.scope fun ms => some (m :: ms.getD []) := rfl
    rw [step, Std.HashMap.getElem?_alter, List.filter_cons]
    by_cases h : m.scope = scope
    · subst h
      simp [ih]
    · simp [h, ih]

/-- Each edit changes its own slot, and nothing else. -/
theorem meets_applyEdits {P Q : Model → Atom → Option Stored → Prop}
    (monoP : ∀ {s t slot root}, s.Le t → P s slot root → P t slot root)
    (monoQ : ∀ {s t slot root}, s.Le t → Q s slot root → Q t slot root) :
    ∀ {edits : List (Atom × (Option Stored → Run (Option Stored)))} {s : Model} {roots : Roots},
    (edits.map Prod.fst).Nodup →
    (∀ e ∈ edits, ∀ t root, s.Le t → P t e.1 root → Meets (e.2 root) t fun r u => Q u e.1 r) →
    (∀ slot ∈ edits.map Prod.fst, P s slot roots[slot]?) →
    Meets (applyEdits edits roots) s fun after t =>
      (∀ slot ∈ edits.map Prod.fst, Q t slot after[slot]?) ∧
      ∀ slot, slot ∉ edits.map Prod.fst → after[slot]? = roots[slot]?
  | [], _, _, _, _, _ => .pure fun _ => ⟨by simp, fun _ _ => rfl⟩
  | (slot, edit) :: rest, s, roots, nodup, each, start => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    unfold applyEdits
    refine .bind (each (slot, edit) (by simp) s _ (.refl _) (start slot (by simp))) fun next t _ le hnext => ?_
    have other : ∀ k, k ≠ slot → (roots.alter slot fun _ => next)[k]? = roots[k]? := by
      intro k hk
      have : (slot == k) = false := by simpa using Ne.symm hk
      rw [Std.HashMap.getElem?_alter, this]
      simp
    refine (meets_applyEdits (P := P) (Q := Q) monoP monoQ nodup.2
      (fun e he u root le' => each e (by simp [he]) u root (le.trans le')) ?_).weaken fun after u _ le' h => ⟨?_, ?_⟩
    · intro k hk
      rw [other k fun eq => nodup.1 (eq ▸ hk)]
      exact monoP le (start k (by simp [hk]))
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [h.2 _ nodup.1, Std.HashMap.getElem?_alter]
        simpa using monoQ le' hnext
      · exact h.1 k hk
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [h.2 k hk.2, other k hk.1]

theorem ofList_get {fields : Fields} (nodup : (fields.map Prod.fst).Nodup) (slot : Atom) :
    (Std.HashMap.ofList fields)[slot]? = fields.lookup slot := by
  cases h : fields.lookup slot with
  | some root =>
    refine Std.HashMap.getElem?_ofList_of_mem (by simp) ?_ ((lookup_iff nodup).mp h)
    exact (List.pairwise_map.mp nodup).imp fun ne => by simpa using ne
  | none =>
    refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
    rw [Bool.eq_false_iff]
    intro present
    rw [List.contains_iff_mem] at present
    obtain ⟨⟨_, root⟩, hf, rfl⟩ := List.mem_map.mp present
    rw [(lookup_iff nodup).mpr hf] at h
    cases h

theorem toList_nodup (roots : Roots) : (roots.toList.map Prod.fst).Nodup :=
  List.pairwise_map.mpr (Std.HashMap.distinct_keys_toList.imp fun ne => by simpa using ne)

theorem toList_lookup (roots : Roots) (slot : Atom) : roots.toList.lookup slot = roots[slot]? := by
  apply Option.ext
  intro root
  rw [lookup_iff (toList_nodup roots), Std.HashMap.mem_toList_iff_getElem?_eq_some]

theorem reads_readRoots {s : Model} {layout : Layout} {head : Option Commit} {st : State}
    (h : HoldsHead s head st) :
    Reads (readRoots (store layout) head) s fun roots => ∀ slot, HoldsSlot s st slot roots[slot]? := by
  cases head with
  | none =>
    have h : st = .empty := h
    subst h
    exact .pure fun slot => by simpa using HoldsSlot.empty s slot
  | some c =>
    obtain ⟨_, fields, holds, nodup, slots⟩ := h
    refine .bind (reads_readFields holds) fun found perm => .pure fun slot => ?_
    rw [ofList_get ((perm.map Prod.fst).nodup_iff.mpr nodup), lookup_perm nodup perm]
    exact slots slot

/-- A stored commit has exactly these details. -/
def HoldsCommit (s : Model) (c : Commit) : Prop :=
  ∃ author message previous base, s.Valid ⟨c.link, c.hash⟩ ∧
    s.HoldsFields c.link (commitFields c.state author message previous base) ∧
    s.atomAt? author.link = some ⟨.str, c.author⟩ ∧ s.atomAt? message.link = some ⟨.str, c.message⟩ ∧
    c.previous = previous.map Stored.link ∧ c.base = base.map Stored.link

theorem HoldsCommit.mono {s t : Model} (le : s.Le t) {c : Commit} (h : HoldsCommit s c) : HoldsCommit t c := by
  obtain ⟨author, message, previous, base, valid, fields, ha, hm, rest⟩ := h
  exact ⟨author, message, previous, base, le.valid valid, fields.mono le, le.atomAt? ha, le.atomAt? hm, rest⟩

theorem commit_lookup {state author message : Stored} {previous base : Option Stored} {found : Fields}
    (perm : found.Perm (commitFields state author message previous base)) :
    found.lookup (info "state") = some state ∧ found.lookup (info "author") = some author ∧
    found.lookup (info "message") = some message ∧ found.lookup (info "previous") = previous ∧
    found.lookup (info "base") = base := by
  have nodup : ((commitFields state author message previous base).map Prod.fst).Nodup := by
    cases previous <;> cases base <;> simp [commitFields, info]
  simp only [lookup_perm nodup perm]
  cases previous <;> cases base <;> simp [commitFields, List.lookup, info_beq]

/-- Reading a commit gives exactly its details. -/
theorem reads_commit {s : Model} {layout : Layout} {c : Commit} (h : HoldsCommit s c) :
    Reads (readCommit (store layout) c.link) s (· = c) := by
  obtain ⟨author, message, previous, base, valid, fields, ha, hm, hp, hb⟩ := h
  refine .bind (reads_stored valid) fun self hself => ?_
  refine .bind (reads_readFields fields) fun found perm => ?_
  obtain ⟨l1, l2, l3, l4, l5⟩ := commit_lookup perm
  have text : ∀ {name : String} {x : Stored} {t : String}, found.lookup (info name) = some x →
      s.atomAt? x.link = some ⟨.str, t⟩ → Reads (readText (store layout) found name) s (· = t) := by
    intro name x t look atom
    unfold readText
    simp only [look]
    refine .bind (reads_atom? atom) fun a ha => ?_
    subst ha
    exact .pure rfl
  simp only [l1]
  refine .bind (text l2 ha) fun a ha => .bind (text l3 hm) fun m hm => .pure ?_
  simp [hself, l4, l5, ha, hm, ← hp, ← hb]

theorem pairs_nodup {moves : List Move}
    (h : ∀ scope, ((moves.filter (·.scope == scope)).map Move.name).Nodup) :
    (moves.map fun m => (m.scope, m.name)).Nodup := by
  induction moves with
  | nil => simp
  | cons m moves ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih fun scope => ?_⟩
    · obtain ⟨other, ho, eq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at eq
      have := h m.scope
      rw [List.filter_cons_of_pos (by simp), List.map_cons, List.nodup_cons] at this
      exact this.1 (eq.2 ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨ho, by simp [eq.1]⟩))
    · have := h scope
      rw [List.filter_cons] at this
      split at this
      · exact (List.nodup_cons.mp this).2
      · exact this

theorem movedTo_after (old : State) (changes : List Change) (moves : List Move) (scope : String) :
    movedTo (old.pointer scope) (moves.filter (·.scope == scope)) = (old.after changes moves).pointer scope := by
  funext name
  simp only [movedTo, State.after, List.find?_filter, Bool.decide_and, Bool.decide_eq_true]
  rfl

/-- What is true of a slot after its edit: what it holds, and that the edit was allowed. -/
def SlotDone (old : State) (changes : List Change) (moves : List Move) (s : Model) (slot : Atom)
    (root : Option Stored) : Prop :=
  HoldsSlot s (old.after changes moves) slot root ∧
  (∀ c ∈ changes, slot = ⟨.members, c.scope⟩ →
    (∀ v ∈ c.remove, old.members c.scope v) ∧ ∀ v ∈ c.add, ¬ old.members c.scope v) ∧
  ∀ scope, slot = ⟨.pointers, scope⟩ → ((moves.filter (·.scope == scope)).map Move.name).Nodup ∧
    ∀ m ∈ moves.filter (·.scope == scope), m.target = none → (old.pointer scope m.name).isSome

theorem meets_storedLink {s : Model} {layout : Layout} {link : Option Link} :
    Meets (storedLink (store layout) link) s fun r t =>
      t = s ∧ r.map Stored.link = link ∧ ∀ x, r = some x → s.Valid x := by
  cases link with
  | none => exact .pure fun _ => ⟨rfl, rfl, by simp⟩
  | some link =>
    refine .bind meets_stored fun x t _ _ h => .pure fun _ => ?_
    obtain ⟨rfl, hl, valid⟩ := h
    exact ⟨rfl, by simp [hl], by rintro _ ⟨⟩; exact valid⟩

/-- A new commit makes exactly the requested changes. It succeeds only if they are all allowed, and the
version it started from still means the same. -/
theorem meets_makeCommit {s : Model} {layout : Layout} {head : Option Commit} {old : State}
    {author message : String} {changes : List Change} {moves : List Move} {base : Option Link}
    (h : HoldsHead s head old) :
    Meets (makeCommit (store layout) head author message changes moves base) s fun r t =>
      old.Allows changes moves ∧ HoldsHead t head old ∧
      ∃ state, HoldsState t state.link (old.after changes moves) ∧
        HoldsCommit t ⟨r.hash, r.link, state, head.map Commit.link, base, author, message⟩ := by
  unfold makeCommit
  refine .bind meets_require fun _ s' _ _ hd => ?_
  obtain ⟨rfl, dist⟩ := hd
  have scopes := distinct_nodup dist
  refine .bind (reads_readRoots h).meets fun roots s' _ _ hroots => ?_
  obtain ⟨rfl, hroots⟩ := hroots
  let groups := (byScope moves).toList
  have groupOf : ∀ g ∈ groups, g.2 = moves.filter (·.scope == g.1) := by
    rintro ⟨scope, ms⟩ hg
    have := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hg
    rw [← byScope_get, this]
    rfl
  let edits : List (Atom × (Option Stored → Run (Option Stored))) :=
    changes.map (fun c => (⟨.members, c.scope⟩, applyChange (store layout) c)) ++
      groups.map fun (scope, moves) => (⟨.pointers, scope⟩, applyMoves (store layout) moves)
  have slots : edits.map Prod.fst = (changes.map fun c => (⟨.members, c.scope⟩ : Atom)) ++
      groups.map fun g => (⟨.pointers, g.1⟩ : Atom) := by
    simp only [edits, List.map_append, List.map_map]
    rfl
  have nodup : (edits.map Prod.fst).Nodup := by
    rw [slots, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr ((List.pairwise_map.mp scopes).imp fun ne eq => ne (by simpa using eq))
    · have groupsNodup : groups.Pairwise fun a b => (a.1 == b.1) = false := Std.HashMap.distinct_keys_toList
      exact List.pairwise_map.mpr (groupsNodup.imp fun {a b} ne eq => by
        have : a.1 = b.1 := by simpa using eq
        simp [this] at ne)
    · intro a ha b hb eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp at eq
  refine .bind (meets_applyEdits (edits := edits) (P := fun t slot root => HoldsSlot t old slot root)
    (Q := SlotDone old changes moves) (fun le h => h.mono le) (fun le h => ⟨h.1.mono le, h.2⟩) nodup ?_
    fun slot _ => hroots slot) fun after t1 _ le1 hafter => ?_
  · intro e he t root _ hold
    rcases List.mem_append.mp he with he | he
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      have hold : HoldsMembers t root (old.members c.scope) := hold
      refine (meets_applyChange hold).weaken fun r u _ _ hr => ⟨?_, ?_, ?_⟩
      · have same : (old.after changes moves).members c.scope =
            fun v => (old.members c.scope v ∧ ¬ v ∈ c.remove) ∨ v ∈ c.add := by
          funext v
          have only : ∀ c' ∈ changes, c'.scope = c.scope → c' = c := fun c' hc' eq =>
            eq_of_nodup scopes hc' hc eq
          simp only [State.after, eq_iff_iff]
          constructor
          · rintro (⟨hm, keep⟩ | ⟨c', hc', eq, hv⟩)
            · exact .inl ⟨hm, fun hv => keep ⟨c, hc, rfl, hv⟩⟩
            · exact .inr (only c' hc' eq ▸ hv)
          · rintro (⟨hm, keep⟩ | hv)
            · exact .inl ⟨hm, fun ⟨c', hc', eq, hv⟩ => keep (only c' hc' eq ▸ hv)⟩
            · exact .inr ⟨c, hc, rfl, hv⟩
        show HoldsMembers u r ((old.after changes moves).members c.scope)
        rw [same]
        exact hr.1
      · intro c' hc' eq
        have := eq_of_nodup scopes hc' hc (by simpa using eq.symm)
        subst this
        exact hr.2
      · intro scope eq
        simp at eq
    · obtain ⟨⟨scope, ms⟩, hg, rfl⟩ := List.mem_map.mp he
      have group : ms = moves.filter (·.scope == scope) := groupOf _ hg
      subst group
      have hold : HoldsPointers t root (old.pointer scope) := hold
      refine (meets_applyMoves hold).weaken fun r u _ _ hr => ⟨?_, ?_, ?_⟩
      · show HoldsPointers u r ((old.after changes moves).pointer scope)
        rw [← movedTo_after]
        exact hr.1
      · intro c _ eq
        simp at eq
      · intro scope' eq
        have : scope = scope' := by simpa using eq
        subst this
        exact hr.2
  obtain ⟨done, rest⟩ := hafter
  have changedSlot : ∀ c ∈ changes, (⟨.members, c.scope⟩ : Atom) ∈ edits.map Prod.fst := fun c hc => by
    rw [slots]
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (f := fun c : Change => (⟨.members, c.scope⟩ : Atom)) hc))
  -- A scope with no edit has no moves.
  have movedSlot : ∀ scope, (⟨.pointers, scope⟩ : Atom) ∉ edits.map Prod.fst →
      moves.filter (·.scope == scope) = [] := by
    intro scope missing
    rw [← byScope_get]
    cases hg : (byScope moves)[scope]? with
    | none => rfl
    | some ms =>
      refine absurd ?_ missing
      rw [slots]
      exact List.mem_append.mpr (.inr (List.mem_map_of_mem (f := fun g : String × List Move => (⟨.pointers, g.1⟩ : Atom))
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg)))
  have all : ∀ slot, HoldsSlot t1 (old.after changes moves) slot after[slot]? := by
    intro slot
    by_cases edited : slot ∈ edits.map Prod.fst
    · exact (done slot edited).1
    · rw [rest slot edited]
      have before := (hroots slot).mono le1
      obtain ⟨kind, scope⟩ := slot
      cases kind <;> try exact before
      · have same : (old.after changes moves).members scope = old.members scope := by
          have none : ∀ c ∈ changes, c.scope ≠ scope := fun c hc eq => edited (eq ▸ changedSlot c hc)
          funext v
          simp only [State.after, eq_iff_iff]
          constructor
          · rintro (⟨hm, _⟩ | ⟨c, hc, eq, _⟩)
            · exact hm
            · exact absurd eq (none c hc)
          · exact fun hm => .inl ⟨hm, fun ⟨c, hc, eq, _⟩ => none c hc eq⟩
        show HoldsMembers t1 _ ((old.after changes moves).members scope)
        rw [same]
        exact before
      · show HoldsPointers t1 _ ((old.after changes moves).pointer scope)
        rw [← movedTo_after, movedSlot scope edited]
        exact before
  have allows : old.Allows changes moves := by
    have inScope : ∀ scope, ((moves.filter (·.scope == scope)).map Move.name).Nodup ∧
        ∀ m ∈ moves.filter (·.scope == scope), m.target = none → (old.pointer scope m.name).isSome := by
      intro scope
      by_cases edited : (⟨.pointers, scope⟩ : Atom) ∈ edits.map Prod.fst
      · exact (done _ edited).2.2 scope rfl
      · rw [movedSlot scope edited]
        simp
    exact ⟨scopes, fun c hc => ((done _ (changedSlot c hc)).2.1 c hc rfl).1,
      fun c hc => ((done _ (changedSlot c hc)).2.1 c hc rfl).2, pairs_nodup fun scope => (inScope scope).1,
      fun m hm => (inScope m.scope).2 m (List.mem_filter.mpr ⟨hm, by simp⟩)⟩
  refine .bind (meets_putFields ?_) fun state t2 _ le2 hstate => ?_
  · rintro ⟨slot, root⟩ hf
    have := all slot
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hf] at this
    exact this.valid
  have holdsState : HoldsState t2 state.link (old.after changes moves) :=
    ⟨_, hstate.2, toList_nodup after, fun slot => by rw [toList_lookup]; exact (all slot).mono le2⟩
  refine .bind meets_putAtom fun authorAt t3 _ le3 ha => ?_
  refine .bind meets_putAtom fun messageAt t4 _ le4 hm => ?_
  refine .bind meets_storedLink fun baseAt t5 _ _ hb => ?_
  obtain ⟨rfl, baseLink, baseValid⟩ := hb
  have le : s'.Le t5 := ((le1.trans le2).trans le3).trans le4
  refine (meets_putFields ?_).weaken fun r t6 _ le6 hr => ?_
  · intro f hf
    simp only [commitFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.mem_toList,
      Option.map_eq_some_iff] at hf
    rcases hf with ((rfl | rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨b, hb, rfl⟩
    · exact (le3.trans le4).valid hstate.1
    · exact le4.valid ha.1
    · exact hm.1
    · obtain ⟨c, hc, rfl⟩ := hp
      subst hc
      exact le.valid h.1
    · exact baseValid b hb
  · refine ⟨allows, h.mono (le.trans le6), state, holdsState.mono ((le3.trans le4).trans le6), ?_⟩
    refine ⟨authorAt, messageAt, _, baseAt, hr.1, hr.2, (le4.trans le6).atomAt? ha.2.2, le6.atomAt? hm.2.2, ?_, baseLink.symm⟩
    cases head <;> rfl

/-- If a commit succeeds, then whatever is stored afterwards:
- reading the commit gives exactly its details
- its state is exactly the old one with the requested changes
- the version it started from still means the same.

It succeeds only if every change was allowed. -/
theorem commit_exact {layout : Layout} {s t u : Model} {head : Option Commit} {old : State}
    {author message : String} {changes : List Change} {moves : List Move} {base : Option Link} {r : Stored}
    (good : s.Good) (start : HoldsHead s head old)
    (made : makeCommit (store layout) head author message changes moves base s = .ok (r, t))
    (later : t.Le u) :
    old.Allows changes moves ∧ HoldsHead u head old ∧
    ∃ state, HoldsState u state.link (old.after changes moves) ∧
      readCommit (store layout) r.link u =
        .ok (⟨r.hash, r.link, state, head.map Commit.link, base, author, message⟩, u) := by
  obtain ⟨_, _, allows, before, state, after, commit⟩ := meets_makeCommit start good r t made
  obtain ⟨_, eq, rfl⟩ := reads_commit (layout := layout) (commit.mono later)
  exact ⟨allows, before.mono later, state, after.mono later, eq⟩

/-! ### Equal versions have equal hashes -/

/-- Trees whose entries have the same meanings have the same hash, if each meaning gives an entry's key and
its triple's hashes. -/
theorem TreeOf.same_hash {P : Meaning β} {pair : β → Hash × Pair} {s t : Model} {a b : Option Stored}
    {xs ys : List (Tree.Entry × β)} (goods : s.Good) (goodt : t.Good) (ha : TreeOf P s a xs) (hb : TreeOf P t b ys)
    (pairs : ∀ x ∈ xs, x.1.keyed = pair x.2) (pairs' : ∀ y ∈ ys, y.1.keyed = pair y.2)
    (perm : (xs.map Prod.snd).Perm (ys.map Prod.snd)) : a.map Stored.hash = b.map Stored.hash := by
  rw [ha.tree.hash goods, hb.tree.hash goodt]
  apply Tree.rootHash_perm
  have left : (xs.map Prod.fst).map Tree.Entry.keyed = (xs.map Prod.snd).map pair := by
    simp only [List.map_map]
    exact List.map_congr_left pairs
  have right : (ys.map Prod.fst).map Tree.Entry.keyed = (ys.map Prod.snd).map pair := by
    simp only [List.map_map]
    exact List.map_congr_left pairs'
  rw [left, right]
  exact perm.map pair

/-- A target's hash depends only on its value and layout. -/
def Target.hash (target : Target) : Hash :=
  match target.layout with
  | none => nodeHash [(atomHash (info "target"), target.value.hash)]
  | some layout => nodeHash [(atomHash (info "layout"), layout.hash), (atomHash (info "target"), target.value.hash)]

theorem HoldsTarget.hash {s : Model} (good : s.Good) {r : Stored} {target : Target} (valid : s.Valid r)
    (h : HoldsTarget s r.link target) : r.hash = target.hash := by
  obtain ⟨value, hash, _, rest⟩ := h
  unfold Target.hash
  split at rest
  · rw [HoldsFields.hash good valid rest]
    simp only [fieldsHash, List.map_cons, List.map_nil, hash]
  · obtain ⟨stored, hash', _, fields⟩ := rest
    rw [HoldsFields.hash good valid fields]
    simp only [fieldsHash, List.map_cons, List.map_nil, hash, hash']

theorem HoldsSlot.same_hash {s t : Model} (goods : s.Good) (goodt : t.Good) {st : State} {slot : Atom}
    {a b : Option Stored} (ha : HoldsSlot s st slot a) (hb : HoldsSlot t st slot b) :
    a.map Stored.hash = b.map Stored.hash := by
  obtain ⟨kind, scope⟩ := slot
  cases kind
  case members =>
    obtain ⟨xs, tree, iff⟩ : HoldsMembers s a (st.members scope) := ha
    obtain ⟨ys, tree', iff'⟩ : HoldsMembers t b (st.members scope) := hb
    refine TreeOf.same_hash (pair := fun v => (Tree.hashKey v.hash, Tree.memberHash, v.hash)) goods goodt tree tree' ?_ ?_ ?_
    · intro x hx
      exact Prod.ext (tree.each x hx).key (Prod.ext (tree.each x hx).edgeHash (tree.each x hx).hash)
    · intro y hy
      exact Prod.ext (tree'.each y hy).key (Prod.ext (tree'.each y hy).edgeHash (tree'.each y hy).hash)
    · rw [List.perm_ext_iff_of_nodup tree.values_nodup tree'.values_nodup]
      intro v
      refine Iff.trans ?_ ((iff v).symm.trans (iff' v) |>.trans ?_) <;> simp
  case pointers =>
    obtain ⟨xs, tree, iff⟩ : HoldsPointers s a (st.pointer scope) := ha
    obtain ⟨ys, tree', iff'⟩ : HoldsPointers t b (st.pointer scope) := hb
    refine TreeOf.same_hash (pair := fun p => (Tree.nameKey p.1, atomHash ⟨.pointer, p.1⟩, p.2.hash)) goods goodt tree tree' ?_ ?_ ?_
    · intro x hx
      exact Prod.ext (tree.each x hx).key
        (Prod.ext (tree.each x hx).edgeHash (HoldsTarget.hash goods (tree.each x hx).child (tree.each x hx).holds))
    · intro y hy
      exact Prod.ext (tree'.each y hy).key
        (Prod.ext (tree'.each y hy).edgeHash (HoldsTarget.hash goodt (tree'.each y hy).child (tree'.each y hy).holds))
    · have nodup : ∀ {u : Model} {root : Option Stored} {zs : List (Tree.Entry × String × Target)},
          TreeOf IsPointer u root zs → (zs.map Prod.snd).Nodup := by
        intro u root zs h
        have names := h.names_nodup
        exact List.pairwise_map.mpr ((List.pairwise_map.mp names).imp fun different eq => different (by rw [eq]))
      rw [List.perm_ext_iff_of_nodup (nodup tree) (nodup tree')]
      rintro ⟨name, target⟩
      refine Iff.trans ?_ ((iff name target).symm.trans (iff' name target) |>.trans ?_) <;> simp
  all_goals
    have ha : a = none := ha
    have hb : b = none := hb
    rw [ha, hb]

/-- Versions with the same members and pointers have the same state hash. It does not depend on how they
were reached, or on which database they are in. -/
theorem HoldsState.same_hash {s t : Model} (goods : s.Good) (goodt : t.Good) {a b : Stored} {st : State}
    (validA : s.Valid a) (validB : t.Valid b) (ha : HoldsState s a.link st) (hb : HoldsState t b.link st) :
    a.hash = b.hash := by
  obtain ⟨fa, holdsA, nodupA, slotsA⟩ := ha
  obtain ⟨fb, holdsB, nodupB, slotsB⟩ := hb
  rw [holdsA.hash goods validA, holdsB.hash goodt validB]
  have general : ∀ f : Atom → Hash, (fa.map fun x => (f x.1, x.2.hash)).Perm (fb.map fun x => (f x.1, x.2.hash)) := by
    intro f
    have keyed : (fa.map fun x => (x.1, x.2.hash)).Perm (fb.map fun x => (x.1, x.2.hash)) := by
      have nodup : ∀ {fs : Fields}, (fs.map Prod.fst).Nodup → (fs.map fun x => (x.1, x.2.hash)).Nodup := by
        intro fs h
        exact List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun ne eq => ne (Prod.mk.inj eq).1)
      have mem : ∀ {fs : Fields}, (fs.map Prod.fst).Nodup → ∀ slot h,
          (slot, h) ∈ fs.map (fun x => (x.1, x.2.hash)) ↔ (fs.lookup slot).map Stored.hash = some h := by
        intro fs nodup slot h
        rw [Option.map_eq_some_iff]
        constructor
        · intro hx
          obtain ⟨⟨k, root⟩, hf, eq⟩ := List.mem_map.mp hx
          simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact ⟨root, (lookup_iff nodup).mpr hf, rfl⟩
        · rintro ⟨root, look, rfl⟩
          exact List.mem_map_of_mem (f := fun x : Atom × Stored => (x.1, x.2.hash)) ((lookup_iff nodup).mp look)
      rw [List.perm_ext_iff_of_nodup (nodup nodupA) (nodup nodupB)]
      rintro ⟨slot, h⟩
      rw [mem nodupA, mem nodupB, (slotsA slot).same_hash goods goodt (slotsB slot)]
    have := keyed.map fun x : Atom × Hash => (f x.1, x.2)
    rw [List.map_map, List.map_map] at this
    exact this
  exact nodeHash_perm (general atomHash)

end PuddingDB.Repo
