import PuddingDB.Graph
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

private structure Builder where
  objects : Array (Hash × Value) := #[]
  values : Std.HashMap Hash Value := {}
  triples : List Triple := []

private def Builder.add (b : Builder) (h : Hash) (value : Value) (pairs : List Pair) : Builder :=
  if b.values.contains h then b
  else { objects := b.objects.push (h, value), values := b.values.insert h value,
         triples := pairs.foldl (fun ts (e, c) => ⟨h, e, c⟩ :: ts) b.triples }

private def Builder.view (b : Builder) : View :=
  { objects := b.objects, values := b.values, triples := b.triples }

/-- The definition of a view: visit each value, computing every hash. -/
private partial def visit (value : Value) : StateM Builder Unit := do
  let edges := value.edges?.getD []
  for (_, arg) in edges do visit arg
  let pairs := if value.edges?.isNone then [] else
    (atomHash headEdge, atomHash value.head) :: edges.map fun (name, arg) => (atomHash name, arg.hash)
  modify (·.add value.hash value pairs)

def ofValues (values : Array Value) : View :=
  (((values.forM visit) : StateM Builder Unit).run {}).2.view

/-- Read stored triples, using their stored hashes. -/
private partial def read (log : Log) (stored : Stored) : StateT Builder IO Value := do
  if let some value := (← get).values[stored.hash]? then return value
  let mut pairs := []
  let value ← match ← log.atom? stored.link, stored.link with
    | none, .at offset => do
      let (head, edges) ← (readEdges log.store offset : IO _)
      pairs := [(← log.atomHash headEdge, ← log.atomHash head)]
      let mut args := []
      for (name, child) in edges do
        let child ← log.stored child
        pairs := (← log.atomHash name, child.hash) :: pairs
        args := (name, ← read log child) :: args
      let some value := assemble? head args | throw (IO.userError "damaged database: invalid value")
      pure value
    | _, _ => (getValue log.store stored.link : IO _)
  modify (·.add stored.hash value pairs)
  return value

def load (log : Log) (commit : Repo.Commit) (visible : String → Bool) : IO View := do
  let mut b : Builder := {}
  for scope in (← Repo.scopes log commit).filter visible do
    for object in ← Repo.scopeObjects log commit scope do
      b := (← (read log object).run b).2
  return b.view

/-- The visible objects whose structure matches a pattern. -/
def select (v : View) (schema : Schema) : Array Value :=
  (v.objects.filter fun (_, value) => schema.accepts 0 value).map Prod.snd

def selectHashes (v : View) (schema : Schema) : Std.HashSet Hash :=
  v.objects.foldl (fun hs (h, value) => if schema.accepts 0 value then hs.insert h else hs) ∅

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

/-- The database as the solver sees it: lookups only, with nothing copied. -/
def source (graph : Graph) (types : Array (Std.HashSet Nat)) : Fixpoint.Source where
  holds := holds graph types
  lookup := lookup graph types
  complete _ _ stored fit := mem_lookup.mpr ⟨rfl, stored, fit⟩

end Stored
end PuddingDB
