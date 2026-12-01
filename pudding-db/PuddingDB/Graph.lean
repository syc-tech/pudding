import PuddingDB.Groups
import Std.Data.HashSet

/-! The one lookup behind every triple query, with a proof that its answers are exact. -/

namespace PuddingDB.Graph

/-- The hashes of a parent, an edge and a child. -/
structure Triple where
  parent : Nat
  edge : Nat
  child : Nat
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- The parts that are known. Any part can be left out. -/
structure Pattern where
  parent : Option Nat := none
  edge : Option Nat := none
  child : Option Nat := none
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- The meaning of a lookup: every known part is equal. -/
def Pattern.Fits (p : Pattern) (t : Triple) : Prop :=
  (∀ x, p.parent = some x → t.parent = x) ∧ (∀ x, p.edge = some x → t.edge = x) ∧
  (∀ x, p.child = some x → t.child = x)

def Pattern.fits (p : Pattern) (t : Triple) : Bool :=
  p.parent.all (· == t.parent) && p.edge.all (· == t.edge) && p.child.all (· == t.child)

theorem all_eq_iff {o : Option Nat} {v : Nat} :
    o.all (· == v) = true ↔ ∀ x, o = some x → v = x := by
  cases o with
  | none => simp
  | some a =>
    constructor
    · intro h x hx
      cases hx
      have h : a = v := by simpa using h
      exact h.symm
    · intro h
      simp [h a rfl]

theorem Pattern.fits_iff {p : Pattern} {t : Triple} : p.fits t = true ↔ p.Fits t := by
  simp only [Pattern.fits, Pattern.Fits, Bool.and_eq_true, all_eq_iff, and_assoc]

/-- The groups that a triple belongs to. -/
def Triple.keys (t : Triple) : List Pattern :=
  [{}, { parent := t.parent }, { edge := t.edge }, { child := t.child }, { edge := t.edge, child := t.child }]

/-- The most specific group that covers a pattern. -/
def Pattern.key (p : Pattern) : Pattern :=
  match p with
  | ⟨some a, _, _⟩ => { parent := some a }
  | ⟨none, e, c⟩ => ⟨none, e, c⟩

theorem Pattern.key_mem {p : Pattern} {t : Triple} (h : p.Fits t) : p.key ∈ t.keys := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨ha, hb, hc⟩ := h
  cases a with
  | some a => simp [Pattern.key, Triple.keys, ha a rfl]
  | none =>
    cases b with
    | none => cases c with
      | none => simp [Pattern.key, Triple.keys]
      | some c => simp [Pattern.key, Triple.keys, hc c rfl]
    | some b => cases c with
      | none => simp [Pattern.key, Triple.keys, hb b rfl]
      | some c => simp [Pattern.key, Triple.keys, hb b rfl, hc c rfl]

/-- A set of triples, with an index proved to contain all of them. -/
structure Graph where
  private mk ::
  triples : Std.HashSet Triple
  private groups : Groups Pattern Triple
  private indexed : ∀ t, t ∈ triples → ∀ k ∈ t.keys, t ∈ (Groups.group groups k).2

def Graph.empty : Graph := ⟨∅, ∅, by simp⟩

def Graph.add (g : Graph) (t : Triple) : Graph where
  triples := g.triples.insert t
  groups := Groups.add t t.keys g.groups
  indexed := by
    intro u hu k hk
    obtain ⟨keep, added⟩ := Groups.add_spec t t.keys g.groups
    rcases Std.HashSet.mem_insert.mp hu with eq | hu
    · have eq : t = u := by simpa using eq
      subst eq
      exact added k hk
    · exact keep k u (g.indexed u hu k hk)

def Graph.ofList (ts : List Triple) : Graph := ts.foldl Graph.add .empty

private theorem mem_foldl (ts : List Triple) (g : Graph) (t : Triple) :
    t ∈ (ts.foldl Graph.add g).triples ↔ t ∈ ts ∨ t ∈ g.triples := by
  induction ts generalizing g with
  | nil => simp
  | cons u ts ih =>
    simp only [List.foldl_cons, ih, Graph.add, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

/-- Building a graph neither loses nor adds triples. -/
theorem Graph.mem_ofList (ts : List Triple) (t : Triple) : t ∈ (Graph.ofList ts).triples ↔ t ∈ ts := by
  simp [Graph.ofList, mem_foldl, Graph.empty]

def Graph.find (g : Graph) (p : Pattern) : List Triple :=
  (Groups.group g.groups p.key).2.filter fun t => g.triples.contains t && p.fits t

/-- A lookup returns exactly the triples that fit its pattern. -/
theorem Graph.mem_find {g : Graph} {p : Pattern} {t : Triple} :
    t ∈ g.find p ↔ t ∈ g.triples ∧ p.Fits t := by
  simp only [Graph.find, List.mem_filter, Bool.and_eq_true, Std.HashSet.contains_iff_mem, Pattern.fits_iff]
  exact ⟨fun h => h.2, fun h => ⟨g.indexed t h.1 _ (Pattern.key_mem h.2), h⟩⟩

end PuddingDB.Graph
