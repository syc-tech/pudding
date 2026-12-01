import Lean

namespace Pudding.Form

/-- Stable wire key, display label, and the actual value supplied to an action. -/
structure Candidate (α : Type) where
  key : String
  label : String
  value : α

inductive Sources (α : Type) where
  | existing (options : Array (Candidate α))
  | create (construct : String → Except String α)
  | either (options : Array (Candidate α)) (construct : String → Except String α)

/-- The type of a checked answer depends on the exact sources supplied by the caller. -/
def Answer {α} : Sources α → Type
  | .existing options => Fin options.size
  | .create _ => String
  | .either options _ => Sum (Fin options.size) String

inductive Origin where
  | existing | create
  deriving Lean.FromJson, Lean.ToJson, BEq

structure Submission where
  origin : Origin
  value : String
  deriving Lean.FromJson, Lean.ToJson

structure OptionView where
  key : String
  label : String
  deriving Lean.ToJson, Lean.FromJson

structure ChoiceView where
  /-- An empty offered query is different from an unavailable query. -/
  options : Option (Array OptionView)
  canCreate : Bool
  deriving Lean.ToJson, Lean.FromJson

def Sources.view {α} (s : Sources α) : ChoiceView :=
  match s with
  | .existing options => ⟨some (options.map describe), false⟩
  | .create _ => ⟨none, true⟩
  | .either options _ => ⟨some (options.map describe), true⟩
where
  describe (v : Candidate α) : OptionView := ⟨v.key, v.label⟩

private def lookup {α} (options : Array (Candidate α)) (key : String) :
    Except String (Fin options.size) := do
  let some index := options.findFinIdx? (fun opt => opt.key == key)
    | throw "The selected value is no longer in this query."
  return index

def Sources.check {α} (s : Sources α) (input : Submission) : Except String (Answer s) :=
  match s, input.origin with
  | .existing xs, .existing => lookup xs input.value
  | .create _, .create => .ok input.value
  | .either xs _, .existing => Sum.inl <$> lookup xs input.value
  | .either _ _, .create => .ok (.inr input.value)
  | _, _ => .error "This source is unavailable for the selected object."

def Sources.resolve {α} (s : Sources α) : Answer s → Except String α :=
  match s with
  | .existing xs => fun (i : Fin xs.size) => .ok xs[i].value
  | .create build => build
  | .either xs build => fun answer => answer.elim (fun i => .ok xs[i].value) build

def Sources.accept {α} (s : Sources α) (input : Submission) : Except String α := do
  s.resolve (← s.check input)

end Pudding.Form
