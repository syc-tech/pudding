import PuddingDB.Load
import PuddingDB.Repo
import PuddingDB.Fixpoint

/-! One version of the database, limited to what the caller may see. Type queries, SQL and Datalog all read
through this, and nothing else. -/

namespace PuddingDB
open Merkle Log Graph

/-- The objects reachable from some scopes, and their triples. Constructor and edge names are not objects. -/
structure View where
  objects : Array (Hash × Value) := #[]
  values : Std.HashMap Hash Value := {}
  triples : List Triple := []
  graph : Thunk Graph := .mk fun _ => .ofList triples

namespace View

def ofLoaded (b : Loaded) : View := { objects := b.objects, values := b.values, triples := b.triples }

private partial def visit (value : Value) : StateM Loaded Unit := do
  unless (← get).values.contains value.hash do
    for (_, arg) in value.edges?.getD [] do visit arg
    modify (·.add ⟨.at 0, value.hash⟩ value value.pairs)

/-- A view of some values that are not stored. Tests compare stored views with this. -/
def ofValues (values : Array Value) : View := ofLoaded ((values.forM visit : StateM Loaded Unit).run {}).2

/-- The view with more values, such as objects translated by rules, and everything inside them. -/
def extend (v : View) (extra : Array Value) : View :=
  ofLoaded ((extra.forM visit : StateM Loaded Unit).run
    { objects := v.objects, values := v.values, triples := v.triples }).2

def load (log : Log) (commit : Repo.Commit) (visible : String → Bool) : IO View := do
  return ofLoaded (← loadState log.store commit.state visible)

/-- The visible objects whose structure matches a pattern. -/
def select (v : View) (schema : Schema) : Array Value :=
  (v.objects.filter fun (_, value) => schema.accepts 0 value).map Prod.snd

def selectHashes (v : View) (schema : Schema) : Std.HashSet Hash :=
  v.objects.foldl (fun hs (h, value) => if schema.accepts 0 value then hs.insert h else hs) ∅

/-- A type query returns exactly the visible values that match. -/
theorem mem_select {b : Loaded} {visible : Value → Prop} (h : b.Exact visible) (schema : Schema) (v : Value) :
    v ∈ (ofLoaded b).select schema ↔ visible v ∧ schema.accepts 0 v = true := by
  simp only [select, ofLoaded, Array.mem_map, Array.mem_filter]
  constructor
  · rintro ⟨⟨k, w⟩, ⟨mem, accepts⟩, rfl⟩
    exact ⟨((h.objects k w).mp mem).1, accepts⟩
  · rintro ⟨hv, accepts⟩
    exact ⟨(v.hash, v), ⟨(h.objects _ _).mpr ⟨hv, rfl⟩, accepts⟩, rfl⟩

theorem mem_selectHashes {b : Loaded} {visible : Value → Prop} (h : b.Exact visible) (schema : Schema) (k : Hash) :
    k ∈ (ofLoaded b).selectHashes schema ↔ ∃ v, visible v ∧ v.hash = k ∧ schema.accepts 0 v = true := by
  have go : ∀ (xs : List (Hash × Value)) (hs : Std.HashSet Hash),
      k ∈ xs.foldl (fun hs (h, value) => if schema.accepts 0 value then hs.insert h else hs) hs ↔
        (∃ v, (k, v) ∈ xs ∧ schema.accepts 0 v = true) ∨ k ∈ hs := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hs
      obtain ⟨a, w⟩ := x
      rw [List.foldl_cons, ih]
      by_cases accepts : schema.accepts 0 w = true
      · simp only [accepts, ↓reduceIte, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons, Prod.mk.injEq]
        grind
      · simp only [accepts, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
        grind
  simp only [selectHashes, ofLoaded, ← Array.foldl_toList, go, Array.mem_toList_iff, h.objects]
  simp [and_assoc]

end View

/-! ### What the Datalog solver can ask -/

namespace Stored

/-- Relation 0 holds the triples. Relation `k + 1` holds the objects that match type `k`. -/
def holds (graph : Graph) (types : Array (Std.HashSet Nat)) : Fixpoint.Fact → Bool
  | ⟨0, [p, e, c]⟩ => graph.triples.contains ⟨p, e, c⟩
  | ⟨k + 1, [x]⟩ => (types.getD k ∅).contains x
  | _ => false

def lookup (graph : Graph) (types : Array (Std.HashSet Nat)) : Nat → List (Option Nat) → List Fixpoint.Fact
  | 0, [p, e, c] => (graph.find ⟨p, e, c⟩).map fun t => ⟨0, [t.parent, t.edge, t.child]⟩
  | k + 1, [some x] => if (types.getD k ∅).contains x then [⟨k + 1, [x]⟩] else []
  | k + 1, [none] => (types.getD k ∅).toList.map fun x => ⟨k + 1, [x]⟩
  | _, _ => []

/-- A lookup returns exactly the stored facts that fit, neither more nor fewer. -/
theorem mem_lookup {graph : Graph} {types : Array (Std.HashSet Nat)} {rel : Nat}
    {known : List (Option Nat)} {f : Fixpoint.Fact} :
    f ∈ lookup graph types rel known ↔
      f.rel = rel ∧ holds graph types f = true ∧ Fixpoint.fits known f.args = true := by
  obtain ⟨r, args⟩ := f
  constructor
  · intro h
    unfold lookup at h
    split at h
    · simp only [List.mem_map, Graph.mem_find, Fixpoint.Fact.mk.injEq] at h
      obtain ⟨t, ⟨ht, fit⟩, rfl, rfl⟩ := h
      have fit := Pattern.fits_iff.mpr fit
      simp only [Pattern.fits, Bool.and_eq_true] at fit
      refine ⟨rfl, ?_, ?_⟩
      · simpa [holds] using ht
      · simp [Fixpoint.fits, fit.1.1, fit.1.2, fit.2]
    · split at h
      · rename_i present
        simp only [List.mem_singleton, Fixpoint.Fact.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simpa [holds] using present, by simp [Fixpoint.fits]⟩
      · simp at h
    · simp only [List.mem_map, Std.HashSet.mem_toList, Fixpoint.Fact.mk.injEq] at h
      obtain ⟨x, present, rfl, rfl⟩ := h
      exact ⟨rfl, by simpa [holds] using present, by simp [Fixpoint.fits]⟩
    · simp at h
  · rintro ⟨rfl, stored, fit⟩
    unfold holds at stored
    split at stored
    · rename_i p e c eq
      simp only [Fixpoint.Fact.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      match known, fit with
      | [a, b, d], fit =>
        simp only [Fixpoint.fits, Bool.and_eq_true, Bool.and_true] at fit
        simp only [lookup, List.mem_map, Graph.mem_find]
        refine ⟨⟨p, e, c⟩, ⟨by simpa using stored, Pattern.fits_iff.mp ?_⟩, rfl⟩
        simp [Pattern.fits, fit.1, fit.2.1, fit.2.2]
      | [], fit | [_], fit | [_, _], fit | _ :: _ :: _ :: _ :: _, fit => simp [Fixpoint.fits] at fit
    · rename_i k x eq
      simp only [Fixpoint.Fact.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      match known, fit with
      | [none], _ =>
        simp only [lookup, List.mem_map, Std.HashSet.mem_toList]
        exact ⟨x, by simpa using stored, rfl⟩
      | [some y], fit =>
        have eq : y = x := by simpa [Fixpoint.fits] using fit
        subst eq
        simp only [lookup, stored, ite_true, List.mem_singleton]
      | [], fit | _ :: _ :: _, fit => simp [Fixpoint.fits] at fit
    · contradiction

/-- What each fact means: one of a visible value's triples, or that a visible value matches a type. -/
def Fact (visible : Value → Prop) (schemas : Array Schema) : Fixpoint.Fact → Prop
  | ⟨0, [p, e, c]⟩ => ∃ v, visible v ∧ v.hash = p ∧ (e, c) ∈ v.pairs
  | ⟨k + 1, [x]⟩ => ∃ schema v, schemas[k]? = some schema ∧ visible v ∧ v.hash = x ∧ schema.accepts 0 v = true
  | _ => False

/-- The solver starts from exactly the facts about the visible values. -/
theorem holds_exact {b : Loaded} {visible : Value → Prop} (h : b.Exact visible) (schemas : Array Schema)
    (f : Fixpoint.Fact) :
    holds (View.ofLoaded b).graph.get (schemas.map (View.ofLoaded b).selectHashes) f = true ↔
      Fact visible schemas f := by
  unfold holds Fact
  split
  · rename_i p e c
    have : (View.ofLoaded b).graph.get = Graph.ofList b.triples := rfl
    rw [this, Std.HashSet.contains_iff_mem, Graph.mem_ofList, h.triples]
  · rename_i k x
    rw [Std.HashSet.contains_iff_mem, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases look : schemas[k]? with
    | none => simp
    | some schema =>
      simp only [Option.map_some, Option.getD_some, View.mem_selectHashes h, Option.some.injEq]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨schema, v, rfl, hv⟩
      · rintro ⟨_, v, rfl, hv⟩; exact ⟨v, hv⟩
  · rename_i not3 not1
    simp

/-- The database as the solver sees it: lookups only, with nothing copied. -/
def source (graph : Graph) (types : Array (Std.HashSet Nat)) : Fixpoint.Source where
  holds := holds graph types
  lookup := lookup graph types
  complete _ _ stored fit := mem_lookup.mpr ⟨rfl, stored, fit⟩

end Stored
end PuddingDB
