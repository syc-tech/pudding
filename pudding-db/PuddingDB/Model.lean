import PuddingDB.Store

/-! A pure model of the log, used only in proofs.

Objects are at any increasing offsets. The index can suggest anything, because a suggestion is always
checked. Theorems hold for every choice of both. -/

namespace PuddingDB.Log
open Merkle

/-- A record after its fallbacks are resolved. -/
inductive Object where
  | atom (atom : Atom)
  | node (hash : Hash) (edges : List Edge)
  deriving DecidableEq

def Object.hash : Object → Hash
  | .atom a => atomHash a
  | .node h _ => h

structure Model where
  objects : Nat → Option Object
  size : Nat

namespace Model

/-- The choices that must not matter: how much space each record uses, and what the index suggests. -/
structure Layout where
  space : Model → Object → Nat
  locate : Model → Hash → Option Nat

def atomAt? (s : Model) : Link → Option Atom
  | .atom a => some a
  | .at i => match s.objects i with
    | some (.atom a) => some a
    | _ => none

def hash? (s : Model) : Link → Option Hash
  | .atom a => some (atomHash a)
  | .at i => (s.objects i).map Object.hash

/-- Add an object after everything else. -/
def append (layout : Layout) (s : Model) (o : Object) : Model where
  objects i := if i = s.size then some o else s.objects i
  size := s.size + 1 + layout.space s o

/-- Either get a result and the next state, or fail. -/
abbrev Run := StateT Model (Except String)

/-- Use a suggested object only if it is the same. If only its hash is the same, fail, as the log does. -/
def place (layout : Layout) (o : Object) : Run Stored := fun s =>
  let add := .ok (⟨.at s.size, o.hash⟩, s.append layout o)
  match layout.locate s o.hash with
  | none => add
  | some i => match s.objects i with
    | none => add
    | some found =>
      if found.hash = o.hash then
        if found = o then .ok (⟨.at i, o.hash⟩, s) else .error "two different values have the same hash"
      else add

def store (layout : Layout) : Store Run where
  fail message := fun _ => .error message
  atom? link := fun s => match link with
    | .atom a => .ok (some a, s)
    | .at i => match s.objects i with
      | some (.atom a) => .ok (some a, s)
      | some (.node ..) => .ok (none, s)
      | none => .error "there is no record"
  node i := fun s => match s.objects i with
    | some (.node _ edges) => .ok (edges, s)
    | _ => .error "expected a node"
  hash link := fun s => match s.hash? link with
    | some h => .ok (h, s)
    | none => .error "there is no record"
  atomHash a := pure (Merkle.atomHash a)
  putAtom a :=
    if a.text.utf8ByteSize ≤ maxInline then pure ⟨.atom a, atomHash a⟩ else place layout (.atom a)
  putNode edges _ := place layout (.node (nodeOf edges).1 (nodeOf edges).2)

/-! ### What stays true -/

/-- A link and its hash agree. -/
def Valid (s : Model) (x : Stored) : Prop := s.hash? x.link = some x.hash

def Below (i : Nat) : Link → Prop
  | .at j => j < i
  | .atom _ => True

/-- Offsets are in use only below the size. Each node has the hash of its triples, and links only backwards. -/
structure Good (s : Model) : Prop where
  bound : ∀ i o, s.objects i = some o → i < s.size
  node : ∀ i h edges, s.objects i = some (.node h edges) →
    (∀ e ∈ edges, Below i e.1 ∧ Below i e.2) ∧
    ∃ parts : List (Stored × Stored), (∀ p ∈ parts, s.Valid p.1 ∧ s.Valid p.2) ∧
      edges = parts.map (fun p => (p.1.link, p.2.link)) ∧ h = nodeHash (parts.map fun p => (p.1.hash, p.2.hash))

/-- Nothing already stored has changed. -/
def Le (s t : Model) : Prop := ∀ i o, s.objects i = some o → t.objects i = some o

theorem Good.empty (size : Nat) : Good ⟨fun _ => none, size⟩ := ⟨by simp, by simp⟩

theorem Le.refl (s : Model) : Le s s := fun _ _ h => h
theorem Le.trans {s t u : Model} (a : Le s t) (b : Le t u) : Le s u := fun i o h => b i o (a i o h)

theorem Le.atomAt? {s t : Model} (le : Le s t) {link : Link} {a : Atom} (h : s.atomAt? link = some a) :
    t.atomAt? link = some a := by
  cases link with
  | atom => exact h
  | «at» i =>
    simp only [Model.atomAt?] at h ⊢
    split at h
    · rename_i found
      rw [le _ _ found]
      exact h
    · contradiction

theorem Le.valid {s t : Model} (le : Le s t) {x : Stored} (h : s.Valid x) : t.Valid x := by
  unfold Valid at *
  cases hl : x.link with
  | atom => rw [hl] at h; exact h
  | «at» i =>
    rw [hl] at h
    simp only [hash?, Option.map_eq_some_iff] at h ⊢
    obtain ⟨o, found, eq⟩ := h
    exact ⟨o, le _ _ found, eq⟩

theorem Good.below {s : Model} (good : s.Good) {x : Stored} (h : s.Valid x) : Below s.size x.link := by
  unfold Valid at h
  cases hl : x.link with
  | atom => trivial
  | «at» i =>
    rw [hl] at h
    simp only [hash?, Option.map_eq_some_iff] at h
    obtain ⟨o, found, _⟩ := h
    exact good.bound _ _ found

/-! ### Reasoning about programs -/

/-- If this succeeds, it keeps everything already stored and its result meets `post`. It can fail if two
different objects have the same hash, or if it is used wrongly. -/
def Meets (x : Run α) (s : Model) (post : α → Model → Prop) : Prop :=
  s.Good → ∀ a t, x s = .ok (a, t) → t.Good ∧ s.Le t ∧ post a t

/-- This always succeeds without changing anything, and its result meets `post`. -/
def Reads (x : Run α) (s : Model) (post : α → Prop) : Prop := ∃ a, x s = .ok (a, s) ∧ post a

theorem Meets.pure {s : Model} {post : α → Model → Prop} {a : α} (h : s.Good → post a s) :
    Meets (pure a) s post := by
  intro good b t eq
  cases eq
  exact ⟨good, .refl _, h good⟩

theorem Meets.fail {s : Model} {post : α → Model → Prop} {layout : Layout} {message : String} :
    Meets ((store layout).fail message) s post := by
  intro _ _ _ eq
  cases eq

theorem Meets.bind {s : Model} {x : Run α} {f : α → Run β} {mid : α → Model → Prop} {post : β → Model → Prop}
    (hx : Meets x s mid) (hf : ∀ a t, t.Good → s.Le t → mid a t → Meets (f a) t post) :
    Meets (x >>= f) s post := by
  intro good b u eq
  change (x s).bind (fun p => f p.1 p.2) = _ at eq
  cases hxs : x s with
  | error e => rw [hxs] at eq; cases eq
  | ok p =>
    rw [hxs] at eq
    obtain ⟨goodt, le, h⟩ := hx good p.1 p.2 hxs
    obtain ⟨goodu, le', h'⟩ := hf p.1 p.2 goodt le h goodt b u eq
    exact ⟨goodu, le.trans le', h'⟩

theorem Meets.weaken {s : Model} {x : Run α} {p q : α → Model → Prop} (h : Meets x s p)
    (imp : ∀ a t, t.Good → s.Le t → p a t → q a t) : Meets x s q := by
  intro good a t eq
  obtain ⟨g, le, hp⟩ := h good a t eq
  exact ⟨g, le, imp a t g le hp⟩

theorem Reads.pure {s : Model} {post : α → Prop} {a : α} (h : post a) : Reads (pure a) s post := ⟨a, rfl, h⟩

theorem Reads.bind {s : Model} {x : Run α} {f : α → Run β} {mid : α → Prop} {post : β → Prop}
    (hx : Reads x s mid) (hf : ∀ a, mid a → Reads (f a) s post) : Reads (x >>= f) s post := by
  obtain ⟨a, eq, h⟩ := hx
  obtain ⟨b, eq', h'⟩ := hf a h
  refine ⟨b, ?_, h'⟩
  change (x s).bind (fun p => f p.1 p.2) = _
  rw [eq]
  exact eq'

theorem Reads.weaken {s : Model} {x : Run α} {p q : α → Prop} (h : Reads x s p) (imp : ∀ a, p a → q a) :
    Reads x s q := by
  obtain ⟨a, eq, hp⟩ := h
  exact ⟨a, eq, imp a hp⟩

theorem Reads.meets {s : Model} {x : Run α} {p : α → Prop} (h : Reads x s p) :
    Meets x s fun a t => t = s ∧ p a := by
  intro good b t eq
  obtain ⟨a, eq', hp⟩ := h
  rw [eq'] at eq
  cases eq
  exact ⟨good, .refl _, rfl, hp⟩

/-- Read each item of a list. -/
theorem Reads.mapM {s : Model} {f : α → Run β} {g : α → β} {xs : List α}
    (h : ∀ x ∈ xs, Reads (f x) s (· = g x)) : Reads (xs.mapM f) s (· = xs.map g) := by
  induction xs with
  | nil => exact .pure rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine .bind (h x (by simp)) fun a ha => .bind (ih fun y hy => h y (by simp [hy])) fun b hb => .pure ?_
    simp [ha, hb]

theorem Reads.mapM_map {s : Model} {f : β → Run γ} {φ : α → β} {g : α → γ} {xs : List α}
    (h : ∀ x ∈ xs, Reads (f (φ x)) s (· = g x)) : Reads ((xs.map φ).mapM f) s (· = xs.map g) := by
  induction xs with
  | nil => exact .pure rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons]
    refine .bind (h x (by simp)) fun a ha => .bind (ih fun y hy => h y (by simp [hy])) fun b hb => .pure ?_
    simp [ha, hb]

/-- Do something for each item of a list. Each result's property must survive later writes. -/
theorem Meets.mapM {s : Model} {f : α → Run β} {post : α → β → Model → Prop} {xs : List α}
    (mono : ∀ x y t u, t.Le u → post x y t → post x y u)
    (h : ∀ x ∈ xs, ∀ t, t.Good → s.Le t → Meets (f x) t (post x)) :
    Meets (xs.mapM f) s fun ys t => ∃ pairs : List (α × β), xs = pairs.map Prod.fst ∧
      ys = pairs.map Prod.snd ∧ ∀ p ∈ pairs, post p.1 p.2 t := by
  induction xs generalizing s with
  | nil => exact .pure fun _ => ⟨[], rfl, rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine .bind (fun good => h x (by simp) s good (.refl _) good) fun y t _ le hy => ?_
    refine .bind (ih fun z hz u gu leu => h z (by simp [hz]) u gu (le.trans leu)) fun ys u _ le' hys => .pure fun _ => ?_
    obtain ⟨pairs, rfl, rfl, all⟩ := hys
    refine ⟨(x, y) :: pairs, rfl, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact mono _ _ _ _ le' hy
    · exact all p hp

/-- Check each item of a list, without changing anything. -/
theorem Meets.forM {s : Model} {f : α → Run PUnit} {post : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, Meets (f x) s fun _ t => t = s ∧ post x) :
    Meets (xs.forM f) s fun _ t => t = s ∧ ∀ x ∈ xs, post x := by
  induction xs with
  | nil => exact .pure fun _ => ⟨rfl, by simp⟩
  | cons x xs ih =>
    change Meets (f x >>= fun _ => xs.forM f) s _
    refine .bind (h x (by simp)) fun _ t _ _ hx => ?_
    obtain ⟨rfl, hx⟩ := hx
    exact (ih fun y hy => h y (by simp [hy])).weaken fun _ u _ _ hu => ⟨hu.1, by simpa [hx] using hu.2⟩

/-- Reordering a mapped list is the same as mapping a reordered one. -/
theorem perm_map {f : α → β} {xs : List α} {ys zs : List β} (perm : ys.Perm zs) (eq : zs = xs.map f) :
    ∃ order : List α, order.Perm xs ∧ ys = order.map f := by
  induction perm generalizing xs with
  | nil => exact ⟨[], by simpa using eq, rfl⟩
  | cons a _ ih =>
    obtain ⟨x, rest, rfl, rfl, tail⟩ := List.map_eq_cons_iff.mp eq.symm
    obtain ⟨order, perm, rfl⟩ := ih tail.symm
    exact ⟨x :: order, perm.cons x, rfl⟩
  | swap a b l =>
    obtain ⟨x, rest, rfl, rfl, tail⟩ := List.map_eq_cons_iff.mp eq.symm
    obtain ⟨y, rest, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp tail
    exact ⟨y :: x :: rest, .swap .., rfl⟩
  | trans _ _ ih ih' =>
    obtain ⟨order, perm, rfl⟩ := ih' eq
    obtain ⟨order', perm', rfl⟩ := ih rfl
    exact ⟨order', perm'.trans perm, rfl⟩

/-! ### The operations -/

theorem reads_atom? {s : Model} {layout : Layout} {link : Link} {a : Atom} (h : s.atomAt? link = some a) :
    Reads ((store layout).atom? link) s (· = some a) := by
  cases link with
  | atom b => cases h; exact ⟨_, rfl, rfl⟩
  | «at» i =>
    simp only [atomAt?] at h
    split at h
    · rename_i found
      cases h
      exact ⟨some a, by simp [store, found], rfl⟩
    · contradiction

theorem reads_node {s : Model} {layout : Layout} {i : Nat} {h : Hash} {edges : List Edge}
    (found : s.objects i = some (.node h edges)) :
    Reads ((store layout).atom? (.at i)) s (· = none) ∧ Reads ((store layout).node i) s (· = edges) :=
  ⟨⟨none, by simp [store, found], rfl⟩, ⟨edges, by simp [store, found], rfl⟩⟩

theorem reads_stored {s : Model} {layout : Layout} {x : Stored} (h : s.Valid x) :
    Reads ((store layout).stored x.link) s (· = x) := by
  refine .bind (mid := (· = x.hash)) ⟨x.hash, ?_, rfl⟩ fun a ha => .pure (by simp [ha])
  unfold Valid at h
  simp [store, h]

theorem reads_atomHash {s : Model} {layout : Layout} (a : Atom) :
    Reads ((store layout).atomHash a) s (· = Merkle.atomHash a) := .pure rfl

theorem meets_stored {s : Model} {layout : Layout} {link : Link} :
    Meets ((store layout).stored link) s fun r t => t = s ∧ r.link = link ∧ s.Valid r := by
  refine .bind (mid := fun h t => t = s ∧ s.hash? link = some h) ?_ fun h t _ _ hh => .pure fun _ => ?_
  · intro good a t eq
    simp only [store] at eq
    split at eq <;> cases eq
    rename_i found
    exact ⟨good, .refl _, rfl, found⟩
  · exact ⟨hh.1, rfl, hh.2⟩

/-- Reading never changes anything, even if it fails. -/
theorem meets_atom? {s : Model} {layout : Layout} {link : Link} :
    Meets ((store layout).atom? link) s fun _ t => t = s := by
  intro good a t eq
  simp only [store] at eq
  split at eq
  · cases eq; exact ⟨good, .refl _, rfl⟩
  · split at eq <;> cases eq <;> exact ⟨good, .refl _, rfl⟩

theorem meets_node {s : Model} {layout : Layout} {i : Nat} :
    Meets ((store layout).node i) s fun _ t => t = s := by
  intro good a t eq
  simp only [store] at eq
  split at eq <;> cases eq
  exact ⟨good, .refl _, rfl⟩

theorem meets_place {s : Model} {layout : Layout} {o : Object}
    (ok : ∀ h edges, o = .node h edges → ∃ parts : List (Stored × Stored),
      (∀ p ∈ parts, s.Valid p.1 ∧ s.Valid p.2) ∧ edges = parts.map (fun p => (p.1.link, p.2.link)) ∧
      h = nodeHash (parts.map fun p => (p.1.hash, p.2.hash))) :
    Meets (place layout o) s fun r t => r.hash = o.hash ∧ ∃ i, r.link = .at i ∧ t.objects i = some o := by
  intro good r t eq
  have added : (s.append layout o).Good ∧ s.Le (s.append layout o) ∧
      (s.append layout o).objects s.size = some o := by
    have le : s.Le (s.append layout o) := by
      intro i o' found
      have := good.bound _ _ found
      simp only [append]
      rw [ite_eq_right (by omega)]
      exact found
    refine ⟨⟨?_, ?_⟩, le, by simp [append]⟩
    · intro i o' found
      simp only [append] at found ⊢
      split at found
      · omega
      · have := good.bound _ _ found; omega
    · intro i h edges found
      simp only [append] at found
      split at found
      · rename_i here
        subst here
        obtain ⟨parts, valid, rfl, hash⟩ := ok h edges (by simpa using found)
        refine ⟨?_, parts, fun p hp => ⟨le.valid (valid p hp).1, le.valid (valid p hp).2⟩, rfl, hash⟩
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ⟨good.below (valid p hp).1, good.below (valid p hp).2⟩
      · obtain ⟨below, parts, valid, rest⟩ := good.node _ _ _ found
        exact ⟨below, parts, fun p hp => ⟨le.valid (valid p hp).1, le.valid (valid p hp).2⟩, rest⟩
  have fresh : Except.ok (⟨.at s.size, o.hash⟩, s.append layout o) = (Except.ok (r, t) : Except String _) →
      t.Good ∧ s.Le t ∧ r.hash = o.hash ∧ ∃ i, r.link = .at i ∧ t.objects i = some o := by
    intro eq
    cases eq
    exact ⟨added.1, added.2.1, rfl, _, rfl, added.2.2⟩
  simp only [place] at eq
  split at eq
  · exact fresh eq
  · split at eq
    · exact fresh eq
    · rename_i found
      split at eq
      · split at eq
        · rename_i same
          cases eq
          exact ⟨good, .refl _, rfl, _, rfl, same ▸ found⟩
        · cases eq
      · exact fresh eq

theorem valid_of_object {s : Model} {r : Stored} {o : Object} {i : Nat} (hash : r.hash = o.hash)
    (link : r.link = .at i) (found : s.objects i = some o) : s.Valid r := by
  simp [Valid, link, hash?, found, hash]

theorem meets_putAtom {s : Model} {layout : Layout} {a : Atom} :
    Meets ((store layout).putAtom a) s fun r t =>
      t.Valid r ∧ r.hash = atomHash a ∧ t.atomAt? r.link = some a := by
  simp only [store]
  split
  · exact .pure fun _ => ⟨rfl, rfl, rfl⟩
  · refine (meets_place (by intro _ _ h; cases h)).weaken fun r t _ _ h => ?_
    obtain ⟨hash, i, link, found⟩ := h
    exact ⟨valid_of_object hash link found, hash, by simp [link, atomAt?, found]⟩

/-- A stored node has the given triples in some order, and their hash. -/
theorem meets_putNode {s : Model} {layout : Layout} {edges : List (Stored × Stored)} {older : Option Nat}
    (valid : ∀ e ∈ edges, s.Valid e.1 ∧ s.Valid e.2) :
    Meets ((store layout).putNode edges older) s fun r t =>
      t.Valid r ∧ r.hash = nodeHash (edges.map fun e => (e.1.hash, e.2.hash)) ∧
      ∃ i links, r.link = .at i ∧ t.objects i = some (.node r.hash links) ∧
        links.Perm (edges.map fun e => (e.1.link, e.2.link)) := by
  have perm := List.mergeSort_perm edges
    (fun a b => pairLe (a.1.hash, a.2.hash) (b.1.hash, b.2.hash))
  refine (meets_place ?_).weaken fun r t _ _ h => ?_
  · intro h links eq
    simp only [nodeOf, Object.node.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, fun p hp => valid p (perm.mem_iff.mp hp), rfl, rfl⟩
  · obtain ⟨hash, i, link, found⟩ := h
    have hash' : r.hash = (nodeOf edges).1 := hash
    refine ⟨valid_of_object hash link found, ?_, i, _, link, by rw [hash']; exact found, ?_⟩
    · rw [hash']
      exact nodeHash_perm (perm.map _)
    · exact perm.map _

/-- A node's hash can be computed from any valid triples that match its links. -/
theorem hash_of_links {s : Model} (good : s.Good) {r : Stored} {i : Nat} {h : Hash} {links : List Edge}
    {parts : List (Stored × Stored)} (valid : s.Valid r) (link : r.link = .at i)
    (found : s.objects i = some (.node h links)) (validParts : ∀ p ∈ parts, s.Valid p.1 ∧ s.Valid p.2)
    (perm : links.Perm (parts.map fun p => (p.1.link, p.2.link))) :
    r.hash = nodeHash (parts.map fun p => (p.1.hash, p.2.hash)) := by
  obtain ⟨_, actual, validActual, rfl, hash⟩ := good.node _ _ _ found
  have : r.hash = h := by
    simp only [Valid, link, hash?, found, Option.map_some, Object.hash, Option.some.injEq] at valid
    exact valid.symm
  rw [this, hash]
  apply nodeHash_perm
  let read : Edge → Pair := fun e => ((s.hash? e.1).getD 0, (s.hash? e.2).getD 0)
  have back : ∀ ps : List (Stored × Stored), (∀ p ∈ ps, s.Valid p.1 ∧ s.Valid p.2) →
      ps.map (fun p => (p.1.hash, p.2.hash)) = (ps.map fun p => (p.1.link, p.2.link)).map read := by
    intro ps hps
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    have := hps p hp
    simp only [Valid] at this
    simp [read, this.1, this.2]
  rw [back _ validActual, back _ validParts]
  exact perm.map _

end Model
end PuddingDB.Log
