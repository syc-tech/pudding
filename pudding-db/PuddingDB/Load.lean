import PuddingDB.Graph
import PuddingDB.StateProofs

/-! Loading the objects and triples that a caller may see, with a proof that they are exactly the right ones. -/

namespace PuddingDB
open Merkle Log Graph

/-! ### What a view means -/

/-- The objects that can be reached from some values by following their edges, including themselves. -/
inductive Reachable (roots : Value → Prop) : Value → Prop
  | root {v : Value} : roots v → Reachable roots v
  | edge {v : Value} {edges : List (Atom × Value)} {e : Atom × Value} :
      Reachable roots v → v.edges? = some edges → e ∈ edges → Reachable roots e.2

/-- A value's own triples, as pairs of an edge and a child. Literals have none. -/
def Value.pairs (v : Value) : List Pair :=
  match v.edges? with
  | none => []
  | some edges => (atomHash headEdge, atomHash v.head) :: edges.map fun e => (atomHash e.1, e.2.hash)

/-- What has been loaded. `links` says where each object is stored, so that a hash is never enough on its
own to treat two objects as the same. -/
structure Loaded where
  objects : Array (Hash × Value) := #[]
  values : Std.HashMap Hash Value := {}
  links : Std.HashMap Hash Link := {}
  triples : List Triple := []

/-- These are exactly the given objects and their triples, and no two of them have the same hash. -/
structure Loaded.Exact (b : Loaded) (visible : Value → Prop) : Prop where
  values : ∀ h v, b.values[h]? = some v ↔ visible v ∧ v.hash = h
  objects : ∀ h v, (h, v) ∈ b.objects ↔ visible v ∧ v.hash = h
  triples : ∀ t, t ∈ b.triples ↔ ∃ v, visible v ∧ v.hash = t.parent ∧ (t.edge, t.child) ∈ v.pairs

/-! ### Loading -/

def Loaded.add (b : Loaded) (stored : Stored) (value : Value) (pairs : List Pair) : Loaded where
  objects := b.objects.push (stored.hash, value)
  values := b.values.insert stored.hash value
  links := b.links.insert stored.hash stored.link
  triples := pairs.foldl (fun ts p => ⟨stored.hash, p.1, p.2⟩ :: ts) b.triples

section
variable {m : Type → Type} [Monad m]

/-- Use an object that has already been loaded. If it is stored somewhere else, compare the values. -/
@[specialize] def reuse (store : Store m) (b : Loaded) (stored : Stored) (known : Value) : m PUnit := do
  if b.links[stored.hash]? = some stored.link then return
  let value ← getValue store stored.link
  Repo.require store (value = known) "two different values have the same hash"

/-- Load each edge's child in turn. -/
@[specialize] def loadEdges {p : Atom × Link → Prop} (load : (e : Atom × Link) → p e → Loaded → m (Pair × Value × Loaded)) :
    (edges : List (Atom × Link)) → (∀ e ∈ edges, p e) → Loaded → m (List (Pair × Atom × Value) × Loaded)
  | [], _, b => return ([], b)
  | e :: rest, all, b => do
    let (pair, value, b) ← load e (all e (by simp)) b
    let (found, b) ← loadEdges load rest (fun x hx => all x (by simp [hx])) b
    return ((pair, e.1, value) :: found, b)

/-- Load an object and everything that can be reached from it. An object is added after its children, so
whatever has been loaded always includes everything that can be reached from it. -/
@[specialize] def loadObject (store : Store m) (link : Link) (hash : Hash) (b : Loaded) : m (Value × Loaded) := do
  match b.values[hash]? with
  | some known =>
    reuse store b ⟨link, hash⟩ known
    return (known, b)
  | none =>
    match ← store.atom? link, _h : link with
    | some a, _ =>
      let some value := literal? a | store.fail "damaged database: invalid literal"
      return (value, b.add ⟨link, hash⟩ value [])
    | none, .atom _ => store.fail "damaged database: not a value"
    | none, .at offset =>
      let (head, edges) ← readEdges store offset
      if all : ∀ e ∈ edges, e.2.rank < link.rank then
        let (found, b) ← loadEdges (p := fun e => e.2.rank < link.rank) (fun e _ b => do
          let name ← store.atomHash e.1
          let child ← store.hash e.2
          let (value, b) ← loadObject store e.2 child b
          return ((name, child), value, b)) edges all b
        let some value := assemble? head (found.map Prod.snd) | store.fail "damaged database: invalid value"
        -- A child can have this object's hash only if two different values have the same hash.
        Repo.require store (!b.values.contains hash) "two different values have the same hash"
        let edge ← store.atomHash headEdge
        let head ← store.atomHash head
        return (value, b.add ⟨link, hash⟩ value ((edge, head) :: found.map Prod.fst))
      else store.fail "damaged database: a link does not point backwards"
termination_by link.rank

/-- Load several objects, sharing whatever they have in common. -/
@[specialize] def loadObjects (store : Store m) : List Stored → Loaded → m Loaded
  | [], b => return b
  | x :: rest, b => do
    let (_, b) ← loadObject store x.link x.hash b
    loadObjects store rest b

@[specialize] def loadScopes (store : Store m) (state : Stored) : List String → Loaded → m Loaded
  | [], b => return b
  | scope :: rest, b => do
    let objects ← Repo.readObjects store state scope
    let b ← loadObjects store objects b
    loadScopes store state rest b

/-- Load everything that can be reached from the visible scopes, and nothing else. -/
@[specialize] def loadState (store : Store m) (state : Stored) (visible : String → Bool) : m Loaded := do
  let scopes ← Repo.readScopes store state
  loadScopes store state (scopes.eraseDups.filter visible) {}

end

/-! ### Reachable values -/

theorem Reachable.mono {p q : Value → Prop} (h : ∀ v, p v → q v) {v : Value} (r : Reachable p v) : Reachable q v := by
  induction r with
  | root hv => exact .root (h _ hv)
  | edge _ edges mem ih => exact .edge ih edges mem

def Closed (p : Value → Prop) : Prop :=
  ∀ v edges, p v → v.edges? = some edges → ∀ e ∈ edges, p e.2

theorem Reachable.closed (p : Value → Prop) : Closed (Reachable p) := fun _ _ h edges _ he => .edge h edges he

theorem Reachable.sub {p q : Value → Prop} (closed : Closed q) (h : ∀ v, p v → q v) {v : Value}
    (r : Reachable p v) : q v := by
  induction r with
  | root hv => exact h _ hv
  | edge _ edges mem ih => exact closed _ _ ih edges _ mem

/-- What can be reached from one value. -/
abbrev Below (v : Value) : Value → Prop := Reachable (· = v)

/-- A closed set that has a value also has everything that can be reached from it. -/
theorem below_sub {q : Value → Prop} (closed : Closed q) {v w : Value} (hv : q v) (r : Below v w) : q w := by
  refine Reachable.sub closed (fun u hu => ?_) r
  rw [hu]
  exact hv

theorem below_iff {v : Value} {edges : List (Atom × Value)} (h : v.edges? = some edges) (w : Value) :
    Below v w ↔ w = v ∨ ∃ e ∈ edges, Below e.2 w := by
  constructor
  · intro r
    induction r with
    | root eq => exact .inl eq
    | @edge u es e _ hes he ih =>
      rcases ih with rfl | ⟨x, hx, hr⟩
      · rw [h] at hes
        cases hes
        exact .inr ⟨e, he, .root rfl⟩
      · exact .inr ⟨x, hx, .edge hr hes he⟩
  · rintro (rfl | ⟨e, he, r⟩)
    · exact .root rfl
    · exact below_sub (Reachable.closed _) (.edge (.root rfl) h he) r

theorem below_literal {v : Value} (h : v.edges? = none) (w : Value) : Below v w ↔ w = v := by
  constructor
  · intro r
    induction r with
    | root eq => exact eq
    | edge _ hes _ ih => rw [ih, h] at hes; cases hes
  · rintro rfl; exact .root rfl

theorem below_size {v w : Value} (r : Below v w) : sizeOf w ≤ sizeOf v := by
  induction r with
  | root eq => rw [eq]; exact Nat.le_refl _
  | edge _ hes he ih => exact Nat.le_trans (Nat.le_of_lt (Value.sizeOf_edge hes he)) ih

/-! ### Hashes -/

theorem Value.hash_literal {v : Value} (h : v.edges? = none) : v.hash = atomHash v.head := by
  rw [Value.hash]
  split
  · rfl
  · rename_i some; rw [h] at some; cases some

theorem Value.hash_pairs {v : Value} {edges : List (Atom × Value)} (h : v.edges? = some edges) :
    v.hash = nodeHash v.pairs := by
  rw [Value.hash]
  split
  · rename_i none; rw [h] at none; cases none
  · rename_i es some
    rw [Value.pairs, some]
    simp only
    congr 2
    exact List.attach_map_val (f := fun e : Atom × Value => (atomHash e.1, e.2.hash))

namespace Log.Model

theorem hash_of_atom {s : Model} {link : Link} {a : Atom} (h : s.atomAt? link = some a) :
    s.hash? link = some (atomHash a) := by
  cases link with
  | atom => cases h; rfl
  | «at» i =>
    simp only [atomAt?] at h
    split at h
    · rename_i found
      cases h
      simp only [hash?, found, Option.map_some, Object.hash]
    · cases h

/-- The hash stored for a value is its own. -/
theorem Holds.hash {s : Model} (good : s.Good) {link : Link} {v : Value} (h : s.Holds link v) :
    s.hash? link = some v.hash := by
  induction h with
  | literal none atom => rw [Value.hash_literal none]; exact hash_of_atom atom
  | @node i h links value first parts edges found perm edge head names _ ih =>
    have self : s.hash? (.at i) = some h := by simp only [hash?, found, Option.map_some, Object.hash]
    rw [self, Value.hash_pairs edges]
    have valid : s.Valid ⟨.at i, h⟩ := self
    have := hash_of_links good (r := ⟨.at i, h⟩)
      (parts := (⟨first.1, atomHash headEdge⟩, ⟨first.2, atomHash value.head⟩) ::
        parts.map fun p => (⟨p.1.1, atomHash p.2.1⟩, ⟨p.1.2, p.2.2.hash⟩)) valid rfl found ?_ ?_
    · rw [show h = (⟨.at i, h⟩ : Stored).hash from rfl, this, Value.pairs, edges]
      simp only [List.map_cons, List.map_map]
      rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hash_of_atom edge, hash_of_atom head⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨hash_of_atom (names q hq), ih q hq⟩
    · refine perm.trans (.of_eq ?_)
      simp only [List.map_cons, List.map_map]
      rfl

/-! ### Succeed exactly, or show a clash -/

/-- Either this succeeds without changing anything, and its result meets `post`, or it fails and `clash`
is true. -/
def Checks (x : Run α) (s : Model) (post : α → Prop) (clash : Prop) : Prop :=
  (∃ a, x s = .ok (a, s) ∧ post a) ∨ (∃ e, x s = .error e) ∧ clash

theorem Reads.checks {s : Model} {x : Run α} {post : α → Prop} {clash : Prop} (h : Reads x s post) :
    Checks x s post clash := .inl h

theorem Checks.bind {s : Model} {x : Run α} {f : α → Run β} {mid : α → Prop} {post : β → Prop} {clash : Prop}
    (hx : Checks x s mid clash) (hf : ∀ a, mid a → Checks (f a) s post clash) :
    Checks (x >>= f) s post clash := by
  change (∃ b, (x s).bind (fun p => f p.1 p.2) = _ ∧ _) ∨ (∃ e, (x s).bind (fun p => f p.1 p.2) = _) ∧ _
  rcases hx with ⟨a, eq, ha⟩ | ⟨⟨e, eq⟩, hc⟩
  · rw [eq]; exact hf a ha
  · rw [eq]; exact .inr ⟨⟨e, rfl⟩, hc⟩

theorem Checks.weaken {s : Model} {x : Run α} {p q : α → Prop} {clash : Prop} (h : Checks x s p clash)
    (imp : ∀ a, p a → q a) : Checks x s q clash := by
  rcases h with ⟨a, eq, ha⟩ | h
  · exact .inl ⟨a, eq, imp a ha⟩
  · exact .inr h

theorem checks_require {s : Model} {layout : Layout} {ok : Bool} {message : String} {clash : Prop}
    (h : ok = false → clash) : Checks (Repo.require (store layout) ok message) s (fun _ => ok = true) clash := by
  cases ok with
  | true => exact .inl ⟨_, rfl, rfl⟩
  | false => exact .inr ⟨⟨message, rfl⟩, h rfl⟩

end Log.Model

open Log.Model

/-- Two different values have the same hash. -/
def Clash (p : Value → Prop) : Prop := ∃ v w, p v ∧ p w ∧ v.hash = w.hash ∧ v ≠ w

/-! ### What stays true while loading -/

structure Loaded.Good (s : Model) (b : Loaded) (p : Value → Prop) : Prop where
  exact' : b.Exact p
  closed : Closed p
  canonical : ∀ v, p v → v.canonical = true
  links : ∀ h link, b.links[h]? = some link → ∃ v, p v ∧ v.hash = h ∧ s.Holds link v

theorem Loaded.Good.congr {s : Model} {b : Loaded} {p q : Value → Prop} (h : b.Good s p) (eq : ∀ v, p v ↔ q v) :
    b.Good s q := by
  have : p = q := funext fun v => propext (eq v)
  rwa [← this]

theorem Loaded.Good.empty (s : Model) : Loaded.Good s {} fun _ => False :=
  ⟨⟨by simp, by simp, by simp⟩, fun _ _ h => h.elim, by simp, by simp⟩

theorem mem_foldl_triples (h : Hash) (pairs : List Pair) (ts : List Triple) (t : Triple) :
    t ∈ pairs.foldl (fun ts p => ⟨h, p.1, p.2⟩ :: ts) ts ↔
      (h = t.parent ∧ (t.edge, t.child) ∈ pairs) ∨ t ∈ ts := by
  induction pairs generalizing ts with
  | nil => simp
  | cons p pairs ih =>
    rw [List.foldl_cons, ih, List.mem_cons, List.mem_cons]
    obtain ⟨parent, edge, child⟩ := t
    obtain ⟨a, b⟩ := p
    simp only [Triple.mk.injEq, Prod.mk.injEq]
    grind

theorem Loaded.Good.add {s : Model} {b : Loaded} {p : Value → Prop} {link : Link} {v : Value} {pairs : List Pair}
    (h : b.Good s p) (new : b.values[v.hash]? = none) (holds : s.Holds link v) (canonical : v.canonical = true)
    (children : ∀ edges, v.edges? = some edges → ∀ e ∈ edges, p e.2)
    (same : ∀ x, x ∈ pairs ↔ x ∈ v.pairs) :
    (b.add ⟨link, v.hash⟩ v pairs).Good s fun w => p w ∨ w = v := by
  have other : ∀ w, p w → w.hash ≠ v.hash := by
    intro w hw eq
    have := (h.exact'.values v.hash w).mpr ⟨hw, eq⟩
    rw [new] at this
    cases this
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k w
    simp only [Loaded.add, Std.HashMap.getElem?_insert, beq_iff_eq]
    split
    · rename_i eq
      subst eq
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨.inr rfl, rfl⟩
      · rintro ⟨hw | rfl, eq⟩
        · exact absurd eq (other w hw)
        · rfl
    · rename_i ne
      rw [h.exact'.values]
      constructor
      · exact fun hw => ⟨.inl hw.1, hw.2⟩
      · rintro ⟨hw | rfl, eq⟩
        · exact ⟨hw, eq⟩
        · exact absurd eq ne
  · intro k w
    simp only [Loaded.add, Array.mem_push, Prod.mk.injEq, h.exact'.objects]
    constructor
    · rintro (hw | ⟨rfl, rfl⟩)
      · exact ⟨.inl hw.1, hw.2⟩
      · exact ⟨.inr rfl, rfl⟩
    · rintro ⟨hw | rfl, eq⟩
      · exact .inl ⟨hw, eq⟩
      · exact .inr ⟨eq.symm, rfl⟩
  · intro t
    simp only [Loaded.add, mem_foldl_triples, h.exact'.triples, same]
    constructor
    · rintro (⟨eq, hp⟩ | ⟨w, hw, rest⟩)
      · exact ⟨v, .inr rfl, eq, hp⟩
      · exact ⟨w, .inl hw, rest⟩
    · rintro ⟨w, hw | rfl, rest⟩
      · exact .inr ⟨w, hw, rest⟩
      · exact .inl rest
  · rintro w edges (hw | rfl) hes e he
    · exact .inl (h.closed w edges hw hes e he)
    · exact .inl (children edges hes e he)
  · rintro w (hw | rfl)
    · exact h.canonical w hw
    · exact canonical
  · intro k l hl
    simp only [Loaded.add, Std.HashMap.getElem?_insert, beq_iff_eq] at hl
    split at hl
    · rename_i eq
      cases hl
      exact ⟨v, .inr rfl, eq, holds⟩
    · obtain ⟨w, hw, rest⟩ := h.links k l hl
      exact ⟨w, .inl hw, rest⟩

/-! ### Loading -/

section Load
variable {s : Model} {layout : Layout} {all : Value → Prop}

theorem checks_reuse (good : s.Good) {b : Loaded} {p : Value → Prop} (hb : b.Good s p) (sub : ∀ v, p v → all v)
    {link : Link} {v known : Value} (holds : s.Holds link v) (canonical : v.canonical = true) (hv : all v)
    (found : b.values[v.hash]? = some known) :
    Checks (reuse (store layout) b ⟨link, v.hash⟩ known) s (fun _ => known = v) (Clash all) := by
  have hk := (hb.exact'.values _ _).mp found
  unfold reuse
  split
  · rename_i same
    obtain ⟨w, hw, hash, held⟩ := hb.links _ _ same
    have eq : w = v := Holds.unique good held holds (hb.canonical w hw) canonical
    have := (hb.exact'.values v.hash w).mpr ⟨hw, hash⟩
    rw [found] at this
    cases this
    exact .inl ⟨_, rfl, eq⟩
  · refine .bind (reads_getValue good holds canonical).checks fun a ha => ?_
    subst ha
    refine (checks_require fun different => ?_).weaken fun _ h => ?_
    · exact ⟨a, known, hv, sub _ hk.1, hk.2.symm, by simpa using different⟩
    · exact (by simpa using h : a = known).symm

theorem checks_loadEdges {φ : Edge × Atom × Value → Atom × Link} {P : Atom × Link → Prop}
    {load : (e : Atom × Link) → P e → Loaded → Run (Pair × Value × Loaded)} :
    ∀ {order : List (Edge × Atom × Value)},
    (∀ q ∈ order, all q.2.2 ∧ (φ q).1 = q.2.1) → Closed all →
    (∀ q ∈ order, ∀ (hp : P (φ q)) b p, Loaded.Good s b p → (∀ v, p v → all v) →
      Checks (load (φ q) hp b) s (fun r => r.1 = (atomHash q.2.1, q.2.2.hash) ∧ r.2.1 = q.2.2 ∧
        r.2.2.Good s fun w => p w ∨ Below q.2.2 w) (Clash all)) →
    ∀ (allP : ∀ e ∈ order.map φ, P e) {b : Loaded} {p : Value → Prop}, b.Good s p → (∀ v, p v → all v) →
    Checks (loadEdges load (order.map φ) allP b) s (fun r =>
      r.1 = order.map (fun q => ((atomHash q.2.1, q.2.2.hash), q.2.1, q.2.2)) ∧
      r.2.Good s fun w => p w ∨ ∃ q ∈ order, Below q.2.2 w) (Clash all)
  | [], _, _, _, _, b, p, hb, _ => by
    refine (Reads.pure ⟨rfl, hb.congr fun v => ?_⟩).checks
    simp
  | q :: order, named, closed, each, allP, b, p, hb, sub => by
    simp only [List.map_cons]
    unfold loadEdges
    refine .bind (each q (by simp) _ b p hb sub) fun r hr => ?_
    obtain ⟨pair, value, b'⟩ := r
    obtain ⟨rfl, rfl, hb'⟩ := hr
    have sub' : ∀ v, p v ∨ Below q.2.2 v → all v := by
      rintro v (hv | hv)
      · exact sub v hv
      · exact below_sub closed (named q (by simp)).1 hv
    refine .bind (checks_loadEdges (fun x hx => named x (by simp [hx])) closed
      (fun x hx => each x (by simp [hx])) _ hb' sub') fun r hr => ?_
    obtain ⟨found, b''⟩ := r
    obtain ⟨rfl, hb''⟩ := hr
    refine (Reads.pure ⟨?_, hb''.congr fun v => ?_⟩).checks
    · simp only [(named q (by simp)).2]
    · simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- Loading an object adds it and everything that can be reached from it, and nothing else. It fails only
if two different values have the same hash. -/
theorem checks_loadObject (good : s.Good) (closed : Closed all) {link : Link} {v : Value} (holds : s.Holds link v)
    (canonical : v.canonical = true) (hv : all v) {b : Loaded} {p : Value → Prop} (hb : b.Good s p)
    (sub : ∀ w, p w → all w) :
    Checks (loadObject (store layout) link v.hash b) s
      (fun r => r.1 = v ∧ r.2.Good s fun w => p w ∨ Below v w) (Clash all) := by
  induction holds generalizing b p with
  | @literal link value none atom =>
    rw [loadObject]
    split
    · rename_i known found
      refine .bind (checks_reuse good hb sub (.literal none atom) canonical hv found) fun _ eq => ?_
      subst eq
      refine (Reads.pure ⟨rfl, hb.congr fun w => ?_⟩).checks
      have hk := ((hb.exact'.values _ _).mp found).1
      exact ⟨.inl, fun h => h.elim id fun r => below_sub hb.closed hk r⟩
    · rename_i missing
      refine .bind (reads_atom? atom).checks fun a ha => ?_
      subst ha
      simp only [literal?_head none]
      refine (Reads.pure ⟨rfl, ?_⟩).checks
      refine (hb.add missing (.literal none atom) canonical ?_ ?_).congr fun w => ?_
      · intro edges hes; rw [none] at hes; cases hes
      · simp [Value.pairs, none]
      · rw [below_literal none]
  | @node i h links value first parts edges found perm edge head names children ih =>
    have holds : s.Holds (.at i) value := .node edges found perm edge head names children
    rw [loadObject]
    split
    · rename_i known present
      refine .bind (checks_reuse good hb sub holds canonical hv present) fun _ eq => ?_
      subst eq
      refine (Reads.pure ⟨rfl, hb.congr fun w => ?_⟩).checks
      have hk := ((hb.exact'.values _ _).mp present).1
      exact ⟨.inl, fun h => h.elim id fun r => below_sub hb.closed hk r⟩
    · rename_i missing
      refine .bind (reads_node found).1.checks fun a ha => ?_
      subst ha
      obtain ⟨read, back⟩ := reads_readEdges (layout := layout) good edges found perm edge head names
      refine .bind read.checks fun r hr => ?_
      obtain ⟨readHead, readRest⟩ := r
      obtain ⟨rfl, order, orderPerm, eq⟩ := hr
      simp only at eq
      subst eq
      have part : ∀ q ∈ order, q ∈ parts := fun q hq => orderPerm.mem_iff.mp hq
      have ranks : ∀ e ∈ order.map (fun q => (q.2.1, q.1.2)), e.2.rank < Link.rank (.at i) := by
        intro e he
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact back q (part q hq)
      dsimp only
      rw [dite_eq_left ranks]
      refine .bind (checks_loadEdges (φ := fun q => (q.2.1, q.1.2)) (all := all) ?_ closed ?_ _ hb sub) fun r hr => ?_
      · intro q hq
        exact ⟨closed _ _ hv edges _ (List.mem_map_of_mem (part q hq)), rfl⟩
      · intro q hq _ b p hb sub
        have mem := List.mem_map_of_mem (f := Prod.snd) (part q hq)
        refine .bind (reads_atomHash _).checks fun name hn => ?_
        refine .bind (mid := (· = q.2.2.hash)) (.inl ⟨_, ?_, rfl⟩) fun child hc => ?_
        · simp only [store, Holds.hash good (children q (part q hq))]
        subst hn hc
        refine .bind (ih q (part q hq) (canonical_edge edges canonical mem) (closed _ _ hv edges _ mem) hb sub)
          fun r hr => ?_
        obtain ⟨value, b'⟩ := r
        obtain ⟨rfl, hb'⟩ := hr
        exact (Reads.pure ⟨rfl, rfl, hb'⟩).checks
      · obtain ⟨loaded, b'⟩ := r
        obtain ⟨rfl, hb'⟩ := hr
        have values : (order.map (fun q => ((atomHash q.2.1, q.2.2.hash), q.2.1, q.2.2))).map Prod.snd =
            order.map Prod.snd := by rw [List.map_map]; rfl
        simp only [values, assemble?_perm edges canonical (orderPerm.map Prod.snd)]
        have below : ∀ w, (∃ q ∈ order, Below q.2.2 w) ↔ ∃ e ∈ parts.map Prod.snd, Below e.2 w := by
          intro w
          constructor
          · rintro ⟨q, hq, r⟩; exact ⟨_, List.mem_map_of_mem (part q hq), r⟩
          · rintro ⟨e, he, r⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
            exact ⟨q, orderPerm.mem_iff.mpr hq, r⟩
        refine .bind (checks_require fun present => ?_) fun _ absent => ?_
        · -- Something loaded below this value has its hash. It is smaller, so it is a different value.
          have present : b'.values.contains value.hash = true := by simpa using present
          rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at present
          obtain ⟨w, stored⟩ := present
          obtain ⟨hw, same⟩ := (hb'.exact'.values _ _).mp stored
          clear stored
          refine ⟨w, value, ?_, hv, same, ?_⟩
          · rcases hw with hw | hw
            · exact sub w hw
            · obtain ⟨e, he, r⟩ := (below w).mp hw
              exact below_sub closed (closed _ _ hv edges e he) r
          · rintro rfl
            rcases hw with hw | hw
            · have := (hb.exact'.values _ _).mpr ⟨hw, rfl⟩
              rw [missing] at this
              cases this
            · obtain ⟨e, he, r⟩ := (below w).mp hw
              have := below_size r
              have := Value.sizeOf_edge edges he
              omega
        · have absent : b'.values[value.hash]? = none := by
            have : b'.values.contains value.hash = false := by simpa using absent
            rw [Std.HashMap.contains_eq_isSome_getElem?] at this
            simpa using this
          refine .bind (reads_atomHash _).checks fun x hx => .bind (reads_atomHash _).checks fun y hy => ?_
          -- The hashes stay as variables, so that Lean does not calculate them.
          refine (Reads.pure ⟨rfl, ?_⟩).checks
          refine (hb'.add absent holds canonical ?_ ?_).congr fun w => ?_
          · intro es hes e he
            rw [edges] at hes
            cases hes
            exact .inr ((below _).mpr ⟨e, he, .root rfl⟩)
          · intro t
            have tail : (order.map (fun q => ((atomHash q.2.1, q.2.2.hash), q.2.1, q.2.2))).map Prod.fst =
                (order.map Prod.snd).map fun e => (atomHash e.1, e.2.hash) := by simp only [List.map_map]; rfl
            rw [tail, Value.pairs, edges, hx, hy]
            simp only [List.mem_cons, ((orderPerm.map Prod.snd).map fun e : Atom × Value => (atomHash e.1, e.2.hash)).mem_iff]
          · rw [below_iff edges, below]
            grind

theorem checks_loadObjects (good : s.Good) (closed : Closed all) :
    ∀ {found : List Stored} {values : Value → Prop},
    (∀ r ∈ found, ∃ v, values v ∧ r.hash = v.hash ∧ s.Holds r.link v ∧ v.canonical = true ∧ all v) →
    ∀ {b : Loaded} {p : Value → Prop}, b.Good s p → (∀ w, p w → all w) →
    Checks (loadObjects (store layout) found b) s (fun b' => ∃ q, b'.Good s q ∧ (∀ w, q w → all w) ∧
      (∀ w, p w → q w) ∧ (∀ w, q w → p w ∨ Reachable values w) ∧
      ∀ r ∈ found, ∀ v, s.Holds r.link v → v.canonical = true → q v) (Clash all)
  | [], _, _, b, p, hb, sub => (Reads.pure ⟨p, hb, sub, fun _ h => h, fun _ => .inl, by simp⟩).checks
  | r :: rest, values, each, b, p, hb, sub => by
    unfold loadObjects
    obtain ⟨v, hv, hash, holds, canonical, inAll⟩ := each r (by simp)
    rw [hash]
    refine .bind (checks_loadObject good closed holds canonical inAll hb sub) fun x hx => ?_
    obtain ⟨_, b'⟩ := x
    obtain ⟨_, hb'⟩ := hx
    refine (checks_loadObjects (values := values) good closed (fun x hx => each x (by simp [hx])) hb' ?_).weaken
      fun b'' h => ?_
    · rintro w (hw | hw)
      · exact sub w hw
      · exact below_sub closed inAll hw
    · obtain ⟨q, hq, subq, keep, only, every⟩ := h
      refine ⟨q, hq, subq, fun w hw => keep w (.inl hw), fun w hw => ?_, fun x hx u hu cu => ?_⟩
      · rcases only w hw with (h | h) | h
        · exact .inl h
        · exact .inr (below_sub (Reachable.closed _) (.root hv) h)
        · exact .inr h
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [Holds.unique good hu holds cu canonical]
          exact keep v (.inr (.root rfl))
        · exact every x hx u hu cu

end Load

/-! ### Loading a version -/

namespace Repo

theorem HoldsState.canonical {s : Model} {link : Link} {st : State} (h : HoldsState s link st) {scope : String}
    {v : Value} (hv : st.object scope v) : v.canonical = true := by
  obtain ⟨fields, _, _, slots⟩ := h
  rcases hv with hv | ⟨name, target, hp, rfl⟩
  · obtain ⟨xs, tree, iff⟩ : HoldsMembers s _ (st.members scope) := slots ⟨.members, scope⟩
    obtain ⟨e, he⟩ := (iff v).mp hv
    exact (tree.each _ he).canonical
  · obtain ⟨xs, tree, iff⟩ : HoldsPointers s _ (st.pointer scope) := slots ⟨.pointers, scope⟩
    obtain ⟨e, he⟩ := (iff name target).mp hp
    have := (tree.each _ he).canonical
    simp only [Target.canonical, Bool.and_eq_true] at this
    exact this.1

/-- Every scope that has an object is listed. -/
theorem reads_scopes {s : Model} {layout : Layout} {state : Stored} {st : State} (h : HoldsState s state.link st) :
    Reads (readScopes (store layout) state) s fun names => ∀ scope v, st.object scope v → scope ∈ names := by
  obtain ⟨fields, holds, nodup, slots⟩ := h
  refine .bind (reads_readFields holds) fun found perm => .pure fun scope v hv => ?_
  have listed : ∀ slot root, fields.lookup slot = some root → slot.text ∈ found.map (·.1.text) := by
    intro slot root look
    exact List.mem_map_of_mem (f := fun f : Atom × Stored => f.1.text) (perm.mem_iff.mpr ((lookup_iff nodup).mp look))
  have nonempty : ∀ {β : Type} {P : Meaning β} {xs : List (Tree.Entry × β)} {x : Tree.Entry × β},
      TreeOf P s none xs → x ∈ xs → False := by
    intro β P xs x tree hx
    have := tree.tree
    unfold Tree.Holds at this
    rw [List.map_eq_nil_iff.mp this] at hx
    simp at hx
  rcases hv with hv | ⟨name, target, hp, rfl⟩
  · obtain ⟨xs, tree, iff⟩ : HoldsMembers s _ (st.members scope) := slots ⟨.members, scope⟩
    obtain ⟨e, he⟩ := (iff v).mp hv
    cases look : fields.lookup (⟨.members, scope⟩ : Atom) with
    | some root => exact listed _ root look
    | none => rw [look] at tree; exact (nonempty tree he).elim
  · obtain ⟨xs, tree, iff⟩ : HoldsPointers s _ (st.pointer scope) := slots ⟨.pointers, scope⟩
    obtain ⟨e, he⟩ := (iff name target).mp hp
    cases look : fields.lookup (⟨.pointers, scope⟩ : Atom) with
    | some root => exact listed _ root look
    | none => rw [look] at tree; exact (nonempty tree he).elim

end Repo

/-- What a caller may see: every object in the visible scopes, and everything that can be reached from them.
Nothing else is included, so this also says what stays hidden. -/
def Visible (st : Repo.State) (visible : String → Bool) : Value → Prop :=
  Reachable fun v => ∃ scope, visible scope = true ∧ st.object scope v

section State
variable {s : Model} {layout : Layout} {state : Stored} {st : Repo.State} {visible : String → Bool}

theorem checks_loadScopes (good : s.Good) (h : Repo.HoldsState s state.link st) :
    ∀ {scopes : List String}, (∀ scope ∈ scopes, visible scope = true) →
    ∀ {b : Loaded} {p : Value → Prop}, b.Good s p → (∀ w, p w → Visible st visible w) →
    Checks (loadScopes (store layout) state scopes b) s (fun b' => ∃ q, b'.Good s q ∧
      (∀ w, q w → Visible st visible w) ∧ (∀ w, p w → q w) ∧
      ∀ scope ∈ scopes, ∀ v, st.object scope v → q v) (Clash (Visible st visible))
  | [], _, b, p, hb, sub => (Reads.pure ⟨p, hb, sub, fun _ h => h, by simp⟩).checks
  | scope :: rest, allowed, b, p, hb, sub => by
    unfold loadScopes
    refine .bind (Repo.reads_objects h scope).checks fun found hf => ?_
    refine .bind (checks_loadObjects (values := st.object scope) good (Reachable.closed _) ?_ hb sub) fun b' hb' => ?_
    · intro r hr
      obtain ⟨v, hv, hash, holds⟩ := hf.1 r hr
      exact ⟨v, hv, hash, holds, h.canonical hv, .root ⟨scope, allowed scope (by simp), hv⟩⟩
    · obtain ⟨q, hq, subq, keep, _, every⟩ := hb'
      refine (checks_loadScopes good h (fun x hx => allowed x (by simp [hx])) hq subq).weaken fun b'' hb'' => ?_
      obtain ⟨q', hq', subq', keep', every'⟩ := hb''
      refine ⟨q', hq', subq', fun w hw => keep' w (keep w hw), fun x hx v hv => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨r, hr, _, holds⟩ := hf.2 v hv
        exact keep' v (every r hr v holds (h.canonical hv))
      · exact every' x hx v hv

/-- Loading gives exactly what the caller may see. It fails only if two different visible values have the
same hash. -/
theorem checks_loadState (good : s.Good) (h : Repo.HoldsState s state.link st) :
    Checks (loadState (store layout) state visible) s (Loaded.Exact · (Visible st visible))
      (Clash (Visible st visible)) := by
  refine .bind (Repo.reads_scopes h).checks fun names hn => ?_
  refine (checks_loadScopes (visible := visible) good h ?_ (.empty s) (by simp)).weaken fun b hb => ?_
  · intro scope hs
    exact (List.mem_filter.mp hs).2
  · obtain ⟨q, hq, sub, _, every⟩ := hb
    refine (hq.congr fun w => ⟨sub w, fun hw => hw.sub hq.closed ?_⟩).exact'
    rintro v ⟨scope, allowed, hv⟩
    exact every scope (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (hn scope v hv), allowed⟩) v hv

/-- If no two visible values share a hash, loading always succeeds and is exact. -/
theorem loadState_exact (good : s.Good) (h : Repo.HoldsState s state.link st)
    (distinct : ¬ Clash (Visible st visible)) :
    ∃ b, loadState (store layout) state visible s = .ok (b, s) ∧ b.Exact (Visible st visible) := by
  rcases checks_loadState (layout := layout) (visible := visible) good h with h | ⟨_, clash⟩
  · exact h
  · exact absurd clash distinct

/-- If two visible values do share a hash, loading fails, so nothing is ever left out without an error. -/
theorem loadState_clash (good : s.Good) (h : Repo.HoldsState s state.link st)
    (clash : Clash (Visible st visible)) : ∃ e, loadState (store layout) state visible s = .error e := by
  rcases checks_loadState (layout := layout) (visible := visible) good h with ⟨b, _, exact'⟩ | ⟨failed, _⟩
  · obtain ⟨v, w, hv, hw, same, ne⟩ := clash
    have first := (exact'.values w.hash v).mpr ⟨hv, same⟩
    have second := (exact'.values w.hash w).mpr ⟨hw, rfl⟩
    rw [first] at second
    cases second
    exact absurd rfl ne
  · exact failed

end State
end PuddingDB
