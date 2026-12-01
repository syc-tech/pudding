import PuddingDB.Model
import PuddingDB.Value
import Std.Data.HashMap
import Std.Data.String.ToInt

/-! Storing values as triples, and reading them back. This is the code the database runs, and the theorems
at the end are about this same code. -/

namespace PuddingDB
open Merkle Log

/-! ### Values as triples -/

/-- A literal, or the constructor of a value that has edges. -/
def Value.head : Value → Atom
  | .str s => ⟨.str, s⟩
  | .int n => ⟨.int, toString n⟩
  | .seq _ => ⟨.seq, ""⟩
  | .ctor name _ => ⟨.ctor, name⟩

/-- A value's other edges, or `none` for a literal. -/
def Value.edges? : Value → Option (List (Atom × Value))
  | .str _ | .int _ => none
  | .seq items => some (items.toList.zipIdx.map fun (item, i) => (⟨.item, toString i⟩, item))
  | .ctor _ args => some (args.toList.map fun (key, arg) => (⟨.arg, key⟩, arg))

theorem Value.sizeOf_edge {value : Value} {edges : List (Atom × Value)} (h : value.edges? = some edges)
    {e : Atom × Value} (he : e ∈ edges) : sizeOf e.2 < sizeOf value := by
  cases value with
  | str | int => simp [edges?] at h
  | seq items =>
    simp only [edges?, Option.some.injEq] at h
    subst h
    obtain ⟨⟨item, i⟩, mem, rfl⟩ := List.mem_map.mp he
    have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx mem))
    simp only [Value.seq.sizeOf_spec] at *
    omega
  | ctor name args =>
    simp only [edges?, Option.some.injEq] at h
    subst h
    obtain ⟨⟨key, arg⟩, mem, rfl⟩ := List.mem_map.mp he
    have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    simp only [Value.ctor.sizeOf_spec, Prod.mk.sizeOf_spec] at *
    omega

def headEdge : Atom := ⟨.head, ""⟩

/-- A value's identity. It depends on nothing but the value. -/
def Value.hash (value : Value) : Hash :=
  match _h : value.edges? with
  | none => atomHash value.head
  | some edges => nodeHash ((atomHash headEdge, atomHash value.head) ::
      edges.attach.map fun ⟨e, _⟩ => (atomHash e.1, e.2.hash))
termination_by sizeOf value
decreasing_by exact Value.sizeOf_edge _h ‹_›

def literal? : Atom → Option Value
  | ⟨.str, s⟩ => some (.str s)
  | ⟨.int, s⟩ => s.toInt?.map .int
  | _ => none

/-- Rebuild a value from its constructor and its other edges, which can be in any order. -/
def assemble? : Atom → List (Atom × Value) → Option Value
  | ⟨.ctor, name⟩, edges =>
    let args := (edges.map fun (edge, arg) => (edge.text, arg)).mergeSort fun a b => a.1 ≤ b.1
    if edges.all (·.1.kind == .arg) && strictlyAscending (args.map Prod.fst) then some (.ctor name args.toArray)
    else none
  | ⟨.seq, ""⟩, edges => do
    let items ← edges.mapM fun (edge, item) =>
      if edge.kind == .item then edge.text.toNat?.map (·, item) else none
    let sorted := items.mergeSort fun a b => a.1 ≤ b.1
    if sorted.map Prod.fst = List.range sorted.length then some (.seq (sorted.map Prod.snd).toArray) else none
  | _, _ => none

section
variable {m : Type → Type} [Monad m]

@[specialize] def olderNode (store : Store m) : Option Link → m (Option (Nat × Std.HashMap Link Link))
  | some (.at offset) => do
    if (← store.atom? (.at offset)).isSome then return none
    return some (offset, Std.HashMap.ofList (← store.node offset))
  | _ => return none

/-- Store a value once. `older` suggests what it replaces, so that it and its arguments can fall back. -/
@[specialize] def putValue (store : Store m) (value : Value) (older : Option Link := none) : m Stored := do
  match _h : value.edges? with
  | none => store.putAtom value.head
  | some args =>
    let base ← olderNode store older
    let edge ← store.putAtom headEdge
    let head ← store.putAtom value.head
    let edges ← args.attach.mapM fun ⟨(name, arg), _⟩ => do
      let edge ← store.putAtom name
      return (edge, ← putValue store arg (base.bind fun (_, old) => old[edge.link]?))
    store.putNode ((edge, head) :: edges) (base.map Prod.fst)
termination_by sizeOf value
decreasing_by exact Value.sizeOf_edge _h ‹_›

/-- The constructor and the other edges of a stored value. -/
@[specialize] def readEdges (store : Store m) (offset : Nat) : m (Atom × List (Atom × Link)) := do
  let edges ← (← store.node offset).mapM fun (edge, child) => do
    let some name ← store.atom? edge | store.fail "damaged database: invalid edge"
    return (name, child)
  let [(_, child)] := edges.filter (·.1.kind == .head)
    | store.fail "damaged database: a value must have one constructor"
  let some head ← store.atom? child | store.fail "damaged database: invalid constructor"
  return (head, edges.filter (!·.1.kind == .head))

def Log.Link.rank : Link → Nat
  | .at offset => offset + 1
  | .atom _ => 0

@[specialize] def getValue (store : Store m) (link : Link) : m Value := do
  match ← store.atom? link, _h : link with
  | some a, _ =>
    let some value := literal? a | store.fail "damaged database: invalid literal"
    return value
  | none, .atom _ => store.fail "damaged database: not a value"
  | none, .at offset =>
    let (head, edges) ← readEdges store offset
    let args ← edges.mapM fun (name, child) => do
      -- Links only point backwards, so this always ends.
      if _ : child.rank < link.rank then return (name, ← getValue store child)
      else store.fail "damaged database: a link does not point backwards"
    let some value := assemble? head args | store.fail "damaged database: invalid value"
    return value
termination_by link.rank

end

/-! ### Reassembly -/

theorem literal?_head {value : Value} (h : value.edges? = none) : literal? value.head = some value := by
  cases value with
  | str => rfl
  | int n => simp [Value.head, literal?]
  | seq | ctor => simp [Value.edges?] at h

theorem strictlyAscending_pairwise {names : List String} (h : strictlyAscending names = true) :
    names.Pairwise (· < ·) := by
  induction names with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      simp only [strictlyAscending, Bool.and_eq_true, decide_eq_true_eq] at h
      have tail := ih h.2
      refine .cons ?_ tail
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact Std.lt_trans h.1 (List.rel_of_pairwise_cons tail hc)

/-- Sorting puts a list back in order, if no two items have the same key. -/
theorem mergeSort_restores {le : α → α → Bool} {lt : α → α → Prop} {xs ys : List α} (perm : ys.Perm xs)
    (sorted : xs.Pairwise lt) (le_of_lt : ∀ a b, lt a b → le a b = true)
    (not_le : ∀ a b, lt a b → ¬ le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) : ys.mergeSort le = xs := by
  refine List.Perm.eq_of_pairwise (le := fun a b => le a b = true) ?_ (List.pairwise_mergeSort trans total ys)
    (sorted.imp fun {a b} h => le_of_lt a b h) ((List.mergeSort_perm ys le).trans perm)
  intro a b ha hb hab hba
  have ha : a ∈ xs := perm.mem_iff.mp (List.mem_mergeSort.mp ha)
  refine Classical.byContradiction fun ne => ?_
  have either : ∀ {l : List α}, l.Pairwise lt → a ∈ l → b ∈ l → lt a b ∨ lt b a := by
    intro l hl
    induction hl with
    | nil => simp
    | cons first _ ih =>
      intro ha hb
      rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
      · exact absurd (ha.trans hb.symm) ne
      · exact .inl (ha ▸ first _ hb)
      · exact .inr (hb ▸ first _ ha)
      · exact ih ha hb
  rcases either sorted ha hb with h | h
  · exact not_le _ _ h hba
  · exact not_le _ _ h hab

theorem mapM_option {f : α → Option β} {g : α → β} {xs : List α} (h : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, h x, ih fun y hy => h y (by simp [hy])]

/-- The order of a canonical value's edges cannot affect what they mean. -/
theorem assemble?_perm {value : Value} {edges found : List (Atom × Value)} (h : value.edges? = some edges)
    (canonical : value.canonical = true) (perm : found.Perm edges) :
    assemble? value.head found = some value := by
  cases value with
  | str | int => simp [Value.edges?] at h
  | ctor name args =>
    simp only [Value.edges?, Option.some.injEq] at h
    simp only [Value.canonical, Bool.and_eq_true] at canonical
    have kinds : found.all (·.1.kind == .arg) = true := by
      rw [List.all_eq_true]
      intro e he
      rw [perm.mem_iff, ← h] at he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      rfl
    have restored : (found.map fun (edge, arg) => (edge.text, arg)).mergeSort
        (fun a b => decide (a.1 ≤ b.1)) = args.toList := by
      apply mergeSort_restores (lt := fun a b => a.1 < b.1)
      · refine (perm.map _).trans (.of_eq ?_)
        rw [← h, List.map_map]
        exact List.map_id' _
      · exact List.pairwise_map.mp (strictlyAscending_pairwise canonical.1)
      · intro a b h
        exact decide_eq_true (Std.le_of_lt h)
      · intro a b h h'
        exact Std.not_le.mpr h (of_decide_eq_true h')
      · intro a b c h h'
        exact decide_eq_true (Std.le_trans (of_decide_eq_true h) (of_decide_eq_true h'))
      · intro a b
        simpa using Std.le_total (a := a.1) (b := b.1)
    simp only [Value.head, assemble?, restored, kinds, canonical.1]
    simp
  | seq items =>
    simp only [Value.edges?, Option.some.injEq] at h
    let back : Atom × Value → Nat × Value := fun e => (e.1.text.toNat?.getD 0, e.2)
    have read : found.mapM (fun (edge, item) =>
        if edge.kind == .item then edge.text.toNat?.map (·, item) else none) = some (found.map back) := by
      apply mapM_option
      intro e he
      rw [perm.mem_iff, ← h] at he
      obtain ⟨⟨item, i⟩, _, rfl⟩ := List.mem_map.mp he
      simp [back]
    have indexed : edges.map back = items.toList.zipIdx.map Prod.swap := by
      rw [← h, List.map_map]
      apply List.map_congr_left
      rintro ⟨item, i⟩ _
      simp [back]
    have firsts : (items.toList.zipIdx.map Prod.swap).map Prod.fst = List.range items.toList.length := by
      rw [List.map_map]
      exact List.zipIdx_map_snd 0 items.toList |>.trans List.range_eq_range'.symm
    have seconds : (items.toList.zipIdx.map Prod.swap).map Prod.snd = items.toList := by
      rw [List.map_map]
      exact List.zipIdx_map_fst 0 items.toList
    have restored : (found.map back).mergeSort (fun a b => decide (a.1 ≤ b.1)) =
        items.toList.zipIdx.map Prod.swap := by
      apply mergeSort_restores (lt := fun a b => a.1 < b.1)
      · exact (perm.map back).trans (.of_eq indexed)
      · rw [← List.pairwise_map (f := Prod.fst) (R := (· < ·)), firsts]
        exact List.pairwise_lt_range
      all_goals (intros; simp_all <;> omega)
    simp only [Value.head, assemble?, read, Option.bind_eq_bind, Option.bind_some, restored, firsts, seconds]
    simp

theorem canonical_edge {value : Value} {edges : List (Atom × Value)} (h : value.edges? = some edges)
    (canonical : value.canonical = true) {e : Atom × Value} (he : e ∈ edges) : e.2.canonical = true := by
  cases value with
  | str | int => simp [Value.edges?] at h
  | seq items =>
    simp only [Value.edges?, Option.some.injEq] at h
    simp only [Value.canonical, Array.all_eq_true'] at canonical
    subst h
    obtain ⟨⟨item, i⟩, mem, rfl⟩ := List.mem_map.mp he
    have mem : item ∈ items := Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx mem)
    exact canonical ⟨item, mem⟩ (Array.mem_attach _ _)
  | ctor name args =>
    simp only [Value.edges?, Option.some.injEq] at h
    simp only [Value.canonical, Bool.and_eq_true, Array.all_eq_true'] at canonical
    subst h
    obtain ⟨arg, mem, rfl⟩ := List.mem_map.mp he
    exact canonical.2 ⟨arg, Array.mem_toList_iff.mp mem⟩ (Array.mem_attach _ _)

theorem edge_not_head {value : Value} {edges : List (Atom × Value)} (h : value.edges? = some edges)
    {e : Atom × Value} (he : e ∈ edges) : (e.1.kind == .head) = false := by
  cases value with
  | str | int => simp [Value.edges?] at h
  | seq items | ctor name args =>
    simp only [Value.edges?, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl

/-! ### Storing and reading -/

namespace Log.Model

/-- A link holds a value: its constructor, and each of its other edges, in any order. -/
inductive Holds (s : Model) : Link → Value → Prop
  | literal {link : Link} {value : Value} : value.edges? = none → s.atomAt? link = some value.head →
      Holds s link value
  | node {i : Nat} {h : Hash} {links : List Edge} {value : Value} {first : Edge}
      {parts : List (Edge × Atom × Value)} : value.edges? = some (parts.map Prod.snd) →
      s.objects i = some (.node h links) → links.Perm (first :: parts.map Prod.fst) →
      s.atomAt? first.1 = some headEdge → s.atomAt? first.2 = some value.head →
      (∀ p ∈ parts, s.atomAt? p.1.1 = some p.2.1) → (∀ p ∈ parts, Holds s p.1.2 p.2.2) →
      Holds s (.at i) value

theorem Holds.mono {s t : Model} (le : s.Le t) {link : Link} {value : Value} (h : s.Holds link value) :
    t.Holds link value := by
  induction h with
  | literal none atom => exact .literal none (le.atomAt? atom)
  | node edges found perm edge head names _ ih =>
    exact .node edges (le _ _ found) perm (le.atomAt? edge) (le.atomAt? head)
      (fun p hp => le.atomAt? (names p hp)) ih

/-- Read a held value's constructor, and its other edges in some order. -/
theorem reads_readEdges {s : Model} {layout : Layout} (good : s.Good) {i : Nat} {h : Hash} {links : List Edge}
    {value : Value} {first : Edge} {parts : List (Edge × Atom × Value)}
    (edges : value.edges? = some (parts.map Prod.snd)) (found : s.objects i = some (.node h links))
    (perm : links.Perm (first :: parts.map Prod.fst)) (edge : s.atomAt? first.1 = some headEdge)
    (head : s.atomAt? first.2 = some value.head) (names : ∀ p ∈ parts, s.atomAt? p.1.1 = some p.2.1) :
    Reads (readEdges (store layout) i) s (fun r => r.1 = value.head ∧ ∃ order : List (Edge × Atom × Value),
      order.Perm parts ∧ r.2 = order.map fun p => (p.2.1, p.1.2)) ∧
    ∀ p ∈ parts, p.1.2.rank < Link.rank (.at i) := by
  -- The names of the edges, as they are read.
  let name : Edge → Atom := fun e => (s.atomAt? e.1).getD default
  have named : ∀ p ∈ parts, name p.1 = p.2.1 := fun p hp => by simp [name, names p hp]
  have nameFirst : name first = headEdge := by simp [name, edge]
  have atoms : ∀ e ∈ links, s.atomAt? e.1 = some (name e) := by
    intro e he
    rcases List.mem_cons.mp (perm.mem_iff.mp he) with rfl | he
    · simp [name, edge]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      simp [name, names p hp]
  have notHead : ∀ p ∈ parts, (p.2.1.kind == .head) = false := fun p hp =>
    edge_not_head edges (List.mem_map_of_mem hp)
  have all : (links.map fun e => (name e, e.2)).Perm
      ((headEdge, first.2) :: parts.map fun p => (p.2.1, p.1.2)) := by
    refine (perm.map _).trans (.of_eq ?_)
    simp only [List.map_cons, nameFirst, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp => by simp [named p hp]
  have heads : (links.map fun e => (name e, e.2)).filter (·.1.kind == .head) = [(headEdge, first.2)] := by
    rw [← List.perm_singleton]
    refine (all.filter _).trans (.of_eq ?_)
    rw [List.filter_cons_of_pos (by rfl), List.filter_eq_nil_iff.mpr]
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    simp [notHead p hp]
  have rest : ((links.map fun e => (name e, e.2)).filter (!·.1.kind == .head)).Perm
      (parts.map fun p => (p.2.1, p.1.2)) := by
    refine (all.filter _).trans (.of_eq ?_)
    rw [List.filter_cons_of_neg (by simp [headEdge]), List.filter_eq_self.mpr]
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    simp [notHead p hp]
  constructor
  · refine .bind (reads_node found).2 fun a ha => ?_
    subst ha
    refine .bind (Reads.mapM (g := fun e => (name e, e.2)) fun e he => ?_) fun a ha => ?_
    · refine .bind (reads_atom? (atoms e he)) fun a ha => ?_
      subst ha
      exact .pure rfl
    · subst ha
      simp only [heads]
      refine .bind (reads_atom? head) fun a ha => ?_
      subst ha
      exact .pure ⟨rfl, perm_map rest rfl⟩
  · intro p hp
    have := ((good.node _ _ _ found).1 p.1
      (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))).2
    cases h : p.1.2 with
    | atom => simp [Link.rank]
    | «at» j =>
      rw [h] at this
      simp only [Below] at this
      simp only [Link.rank]
      omega

/-- Reading a held value always succeeds, and gives exactly that value. -/
theorem reads_getValue {s : Model} {layout : Layout} (good : s.Good) {link : Link} {value : Value}
    (h : s.Holds link value) (canonical : value.canonical = true) :
    Reads (getValue (store layout) link) s (· = value) := by
  induction h with
  | literal none atom =>
    rw [getValue]
    refine .bind (reads_atom? atom) fun a ha => ?_
    subst ha
    simp only [literal?_head none]
    exact .pure rfl
  | @node i h links value first parts edges found perm edge head names _ ih =>
    rw [getValue]
    refine .bind (reads_node found).1 fun a ha => ?_
    subst ha
    obtain ⟨read, back⟩ := reads_readEdges (layout := layout) good edges found perm edge head names
    refine .bind read fun r hr => ?_
    obtain ⟨readHead, readRest⟩ := r
    obtain ⟨rfl, order, orderPerm, eq⟩ := hr
    refine .bind (mid := (· = order.map Prod.snd)) ?_ fun args ha => ?_
    · simp only at eq
      simp only [eq]
      refine Reads.mapM_map fun p hp => ?_
      have hp : p ∈ parts := orderPerm.mem_iff.mp hp
      have := back p hp
      simp only [this, ↓reduceDIte]
      refine .bind (ih p hp (canonical_edge edges canonical (List.mem_map_of_mem hp))) fun a ha => ?_
      subst ha
      exact .pure rfl
    · subst ha
      simp only [assemble?_perm edges canonical (orderPerm.map _)]
      exact .pure rfl

theorem meets_olderNode {s : Model} {layout : Layout} {older : Option Link} :
    Meets (olderNode (store layout) older) s fun _ t => t = s := by
  unfold olderNode
  split
  · refine .bind meets_atom? fun a t _ _ same => ?_
    subst same
    split
    · exact .pure fun _ => rfl
    · exact .bind meets_node fun _ _ _ _ same => .pure fun _ => same
  · exact .pure fun _ => rfl

/-- A link holds only one value, so equal links mean equal values. -/
theorem Holds.unique {s : Model} (good : s.Good) {link : Link} {v w : Value} (hv : s.Holds link v)
    (hw : s.Holds link w) (cv : v.canonical = true) (cw : w.canonical = true) : v = w := by
  let layout : Layout := ⟨fun _ _ => 0, fun _ _ => none⟩
  obtain ⟨_, first, rfl⟩ := reads_getValue (layout := layout) good hv cv
  obtain ⟨_, second, rfl⟩ := reads_getValue (layout := layout) good hw cw
  rw [first] at second
  cases second
  rfl

/-- Storing a value gives its own hash, and a link that holds it. -/
theorem meets_putValue {s : Model} {layout : Layout} (value : Value) (older : Option Link) :
    Meets (putValue (store layout) value older) s fun r t =>
      t.Valid r ∧ r.hash = value.hash ∧ t.Holds r.link value := by
  rw [putValue, Value.hash]
  split
  · rename_i none
    refine meets_putAtom.weaken fun r t _ _ h => ?_
    exact ⟨h.1, h.2.1, .literal none h.2.2⟩
  · rename_i args edges
    -- Whatever is suggested as an older version, looking at it changes nothing.
    refine .bind meets_olderNode fun base t _ _ same => ?_
    subst same
    refine .bind meets_putAtom fun edge t1 _ _ hedge => ?_
    refine .bind meets_putAtom fun head t2 _ le2 hhead => ?_
    refine .bind (Meets.mapM (post := fun (x : {e // e ∈ args}) (y : Stored × Stored) t =>
        (t.Valid y.1 ∧ y.1.hash = atomHash x.1.1 ∧ t.atomAt? y.1.link = some x.1.1) ∧
        (t.Valid y.2 ∧ y.2.hash = x.1.2.hash ∧ t.Holds y.2.link x.1.2)) ?_ ?_) fun ys t3 _ le3 hys => ?_
    · intro _ _ _ _ le h
      exact ⟨⟨le.valid h.1.1, h.1.2.1, le.atomAt? h.1.2.2⟩, le.valid h.2.1, h.2.2.1, h.2.2.2.mono le⟩
    · rintro ⟨⟨name, arg⟩, mem⟩ _ t _ _
      refine .bind meets_putAtom fun a u _ _ ha => ?_
      refine .bind (meets_putValue arg _) fun b v _ le hb => .pure fun _ => ?_
      exact ⟨⟨le.valid ha.1, ha.2.1, le.atomAt? ha.2.2⟩, hb⟩
    obtain ⟨pairs, argsEq, rfl, all⟩ := hys
    refine (meets_putNode ?_).weaken fun r u _ le4 h => ?_
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(le2.trans le3).valid hedge.1, le3.valid hhead.1⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ⟨(all p hp).1.1, (all p hp).2.1⟩
    obtain ⟨valid, hash, i, links, link, found, perm⟩ := h
    refine ⟨valid, ?_, ?_⟩
    · rw [hash, argsEq]
      simp only [List.map_cons, List.map_map, hedge.2.1, hhead.2.1]
      congr 2
      exact List.map_congr_left fun p hp => by simp [(all p hp).1.2.1, (all p hp).2.2.1]
    · rw [link]
      refine .node (parts := pairs.map fun p => ((p.2.1.link, p.2.2.link), p.1.1))
        (first := (edge.link, head.link)) ?_ found ?_ ?_ ?_ ?_ ?_
      · have := congrArg (List.map Subtype.val) argsEq
        rw [List.attach_map_subtype_val, List.map_map] at this
        rw [edges, List.map_map]
        exact congrArg some this
      · refine perm.trans (.of_eq ?_)
        simp only [List.map_cons, List.map_map]
        rfl
      · exact ((le2.trans le3).trans le4).atomAt? hedge.2.2
      · exact (le3.trans le4).atomAt? hhead.2.2
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact le4.atomAt? (all p hp).1.2.2
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (all p hp).2.2.2.mono le4
termination_by sizeOf value
decreasing_by exact Value.sizeOf_edge ‹_› mem

/-- Once a value is stored, reading it back gives exactly that value, whatever is stored afterwards. -/
theorem getValue_putValue {layout : Layout} {s t u : Model} {value : Value} {older : Option Link} {r : Stored}
    (good : s.Good) (canonical : value.canonical = true)
    (stored : putValue (store layout) value older s = .ok (r, t)) (later : t.Le u) (goodu : u.Good) :
    getValue (store layout) r.link u = .ok (value, u) := by
  obtain ⟨_, _, _, _, holds⟩ := meets_putValue value older good r t stored
  obtain ⟨_, eq, rfl⟩ := reads_getValue (layout := layout) goodu (holds.mono later) canonical
  exact eq

end Log.Model
end PuddingDB
