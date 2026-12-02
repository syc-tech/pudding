import PuddingDB.Lens
import PuddingDB.Value
import PuddingDB.Instances

/-! Translations between shapes of objects, written as two patterns with shared variables. A rule is
data, so applications register rules with the server instead of importing each other's formats. -/

namespace PuddingDB

/-- A value with variables. `keep` matches anything, and is kept unchanged when a view is written back. -/
inductive Pat where
  | var (n : Nat)
  | keep
  | lit (v : Value)
  | seq (items : List Pat)
  | ctor (name : String) (args : List (String × Pat))
  deriving Inhabited, Repr, Encode, Decode

abbrev Bindings := List (Nat × Value)

namespace Pat

mutual
/-- Match a value, giving the value of each variable. A variable used twice must match equal values. -/
def capture : Pat → Value → Bindings → Option Bindings
  | .var n, v, b => match b.lookup n with
    | some w => if w == v then some b else none
    | none => some ((n, v) :: b)
  | .keep, _, b => some b
  | .lit w, v, b => if w == v then some b else none
  | .seq ps, .seq vs, b => captureItems ps vs.toList b
  | .ctor name ps, .ctor name' vs, b => if name == name' then captureArgs ps vs.toList b else none
  | _, _, _ => none
def captureItems : List Pat → List Value → Bindings → Option Bindings
  | [], [], b => some b
  | p :: ps, v :: vs, b => (capture p v b).bind (captureItems ps vs)
  | _, _, _ => none
def captureArgs : List (String × Pat) → List (String × Value) → Bindings → Option Bindings
  | [], [], b => some b
  | (k, p) :: ps, (k', v) :: vs, b => if k == k' then (capture p v b).bind (captureArgs ps vs) else none
  | _, _, _ => none
end

mutual
/-- Fill in the variables. `keep` takes the value at the same place in `old`, if there is one. -/
def fill (b : Bindings) : Pat → Option Value → Option Value
  | .var n, _ => b.lookup n
  | .keep, old => old
  | .lit w, _ => some w
  | .seq ps, old => (fillItems b ps (match old with | some (.seq vs) => vs.toList | _ => [])).map (.seq ·.toArray)
  | .ctor name ps, old =>
    (fillArgs b ps (match old with | some (.ctor n vs) => if n == name then vs.toList else [] | _ => [])).map
      (.ctor name ·.toArray)
def fillItems (b : Bindings) : List Pat → List Value → Option (List Value)
  | [], _ => some []
  | p :: ps, old => do
    let v ← fill b p old.head?
    return v :: (← fillItems b ps old.tail)
def fillArgs (b : Bindings) : List (String × Pat) → List (String × Value) → Option (List (String × Value))
  | [], _ => some []
  | (k, p) :: ps, old => do
    let v ← fill b p ((old.find? (·.1 == k)).map (·.2))
    return (k, v) :: (← fillArgs b ps old)
end

end Pat

/-- A translation: a source pattern and a view pattern over the same variables. -/
structure Rule where
  source : Pat
  view : Pat
  deriving Inhabited, Repr, Encode, Decode

namespace Lens

/-- Make a lawful lens from any reading and writing functions, by checking each write. A write that
would not read back as written is refused, and an unchanged view is never rewritten. -/
def checked [DecidableEq V] (get : S → Option V) (write : V → S → Option S) (make : V → Option S) :
    Lens S V where
  get := get
  put v s := if get s = some v then some s else
    match write v s with
    | some s' => if get s' = some v then some s' else none
    | none => none
  create v := match make v with
    | some s => if get s = some v then some s else none
    | none => none
  get_put s v h := by simp [h]
  put_get s s' v h := by
    by_cases same : get s = some v
    · simp only [same, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ same
    · simp only [same, ↓reduceIte] at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; assumption
        · simp at h
      · simp at h
  create_get v s h := by
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; assumption
      · simp at h
    · simp at h

end Lens

/-- The lens of a rule. Writing a view changes only the parts of the source that its variables cover. -/
def Rule.lens (r : Rule) : Lens Value Value :=
  Lens.checked
    (fun s => do r.view.fill (← r.source.capture s []) none)
    (fun v s => do r.source.fill (← r.view.capture v []) (some s))
    (fun v => do r.source.fill (← r.view.capture v []) none)

/-! ### Places inside a value -/

inductive Step where
  | arg (name : String)
  | item (index : Nat)
  deriving DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

def Value.at? : Value → List Step → Option Value
  | v, [] => some v
  | .ctor _ args, .arg k :: rest => (args.find? (·.1 == k)).bind fun (_, v) => Value.at? v rest
  | .seq items, .item i :: rest => items[i]?.bind fun v => Value.at? v rest
  | _, _ => none

def Value.replace : Value → List Step → Value → Option Value
  | _, [], w => some w
  | .ctor n args, .arg k :: rest, w => do
    let i ← args.findIdx? (·.1 == k)
    let (_, v) ← args[i]?
    return .ctor n (args.setIfInBounds i (k, ← Value.replace v rest w))
  | .seq items, .item i :: rest, w => do
    let v ← items[i]?
    return .seq (items.setIfInBounds i (← Value.replace v rest w))
  | _, _, _ => none

/-- The lens onto the value at one place. -/
def focus (path : List Step) : Lens Value Value :=
  Lens.checked (Value.at? · path) (fun w v => Value.replace v path w) (fun _ => none)

/-- Every place in a value whose value the rule can read, with what it reads. -/
partial def Rule.occurrences (r : Rule) (v : Value) : Array (List Step × Value) :=
  go v [] #[]
where
  go (v : Value) (path : List Step) (out : Array (List Step × Value)) : Array (List Step × Value) :=
    let out := match r.lens.get v with
      | some view => out.push (path.reverse, view)
      | none => out
    match v with
    | .ctor _ args => args.foldl (fun out (k, w) => go w (.arg k :: path) out) out
    | .seq items => items.zipIdx.foldl (fun out (w, i) => go w (.item i :: path) out) out
    | _ => out

end PuddingDB
