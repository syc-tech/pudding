import Lean

namespace PuddingDB
open Lean

/-- A literal, a sequence, or a data constructor applied to named arguments. No type is recorded. -/
inductive Value where
  | str (value : String)
  | int (value : Int)
  | seq (items : Array Value)
  | ctor (name : String) (args : Array (String × Value))
  deriving Hashable, Inhabited, Repr

/- `deriving BEq` gives an opaque function here, so nothing could be proved about it. -/
mutual
def Value.beq : Value → Value → Bool
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .seq ⟨xs⟩, .seq ⟨ys⟩ => Value.beqItems xs ys
  | .ctor a ⟨xs⟩, .ctor b ⟨ys⟩ => a == b && Value.beqArgs xs ys
  | _, _ => false

def Value.beqItems : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && Value.beqItems xs ys
  | _, _ => false

def Value.beqArgs : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (a, x) :: xs, (b, y) :: ys => a == b && x.beq y && Value.beqArgs xs ys
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

mutual
theorem Value.eq_of_beq : ∀ (a b : Value), a.beq b = true → a = b
  | .str a, b, h => by cases b <;> simp_all [Value.beq]
  | .int a, b, h => by cases b <;> simp_all [Value.beq]
  | .seq ⟨xs⟩, b, h => by
    cases b with
    | seq ys =>
      obtain ⟨ys⟩ := ys
      rw [Value.beq] at h
      rw [Value.eq_of_beqItems xs ys h]
    | str | int | ctor => simp [Value.beq] at h
  | .ctor a ⟨xs⟩, b, h => by
    cases b with
    | ctor b ys =>
      obtain ⟨ys⟩ := ys
      simp only [Value.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Value.eq_of_beqArgs xs ys h.2]
    | str | int | seq => simp [Value.beq] at h

theorem Value.eq_of_beqItems : ∀ (xs ys : List Value), Value.beqItems xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Value.beqItems]
  | x :: xs, ys, h => by
    cases ys with
    | nil => simp [Value.beqItems] at h
    | cons y ys =>
      simp only [Value.beqItems, Bool.and_eq_true] at h
      rw [Value.eq_of_beq x y h.1, Value.eq_of_beqItems xs ys h.2]

theorem Value.eq_of_beqArgs : ∀ (xs ys : List (String × Value)), Value.beqArgs xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> simp_all [Value.beqArgs]
  | (a, x) :: xs, ys, h => by
    cases ys with
    | nil => simp [Value.beqArgs] at h
    | cons y ys =>
      obtain ⟨b, y⟩ := y
      simp only [Value.beqArgs, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Value.eq_of_beq x y h.1.2, Value.eq_of_beqArgs xs ys h.2]
end

mutual
theorem Value.beq_self : ∀ (a : Value), a.beq a = true
  | .str _ | .int _ => by simp [Value.beq]
  | .seq ⟨xs⟩ => by rw [Value.beq]; exact Value.beqItems_self xs
  | .ctor _ ⟨xs⟩ => by simp only [Value.beq, beq_self_eq_true, Bool.true_and]; exact Value.beqArgs_self xs

theorem Value.beqItems_self : ∀ (xs : List Value), Value.beqItems xs xs = true
  | [] => by rw [Value.beqItems]
  | x :: xs => by rw [Value.beqItems, Value.beq_self x, Value.beqItems_self xs]; rfl

theorem Value.beqArgs_self : ∀ (xs : List (String × Value)), Value.beqArgs xs xs = true
  | [] => by rw [Value.beqArgs]
  | (a, x) :: xs => by simp [Value.beqArgs, Value.beq_self x, Value.beqArgs_self xs]
end

/-- `==` is true exactly when two values are equal. -/
instance : LawfulBEq Value where
  eq_of_beq h := Value.eq_of_beq _ _ h
  rfl := Value.beq_self _

instance : DecidableEq Value := instDecidableEqOfLawfulBEq

/-- Put arguments in canonical order. Repeated names are kept, so `Value.canonical` can reject them. -/
def Value.make (name : String) (args : Array (String × Value)) : Value :=
  .ctor name (args.toList.mergeSort (fun a b => a.1 ≤ b.1)).toArray

def strictlyAscending : List String → Bool
  | a :: b :: rest => decide (a < b) && strictlyAscending (b :: rest)
  | _ => true

/-- Each value has one valid form, with strictly ascending argument names at every level. -/
def Value.canonical : Value → Bool
  | .str _ | .int _ => true
  | .seq items => items.attach.all fun ⟨item, _⟩ => item.canonical
  | .ctor _ args => strictlyAscending (args.toList.map Prod.fst) &&
      args.attach.all fun ⟨arg, _⟩ => arg.2.canonical
termination_by value => sizeOf value
decreasing_by
  all_goals simp_wf
  · have := Array.sizeOf_lt_of_mem ‹_ ∈ items›; omega
  · have := Array.sizeOf_lt_of_mem ‹_ ∈ args›
    have : sizeOf arg.2 < sizeOf arg := by cases arg; simp; omega
    omega

/-- The arguments in the requested order, if the constructor and its argument names match exactly. -/
def Value.fields? (value : Value) (name : String) (names : Array String) : Option (Array Value) := do
  let .ctor actual args := value | none
  guard (actual == name && args.size == names.size)
  names.mapM fun key => (args.find? (·.1 == key)).map Prod.snd

partial def Value.toJson : Value → Json
  | .str s => .str s
  | .int n => Lean.toJson n
  | .seq xs => .arr (xs.map Value.toJson)
  | .ctor "Bool.true" #[] => .bool true
  | .ctor "Bool.false" #[] => .bool false
  | .ctor name args => Json.mkObj [(name, Json.mkObj (args.toList.map fun (k, v) => (k, v.toJson)))]

partial def Value.fromJson? : Json → Except String Value
  | .str s => return .str s
  | .num n => return .int (← Lean.fromJson? (.num n))
  | .bool b => return .ctor (if b then "Bool.true" else "Bool.false") #[]
  | .arr xs => return .seq (← xs.mapM Value.fromJson?)
  | .null => throw "null is not a value"
  | .obj fields => do
    let #[(name, .obj args)] := fields.toArray | throw "expected one constructor with named arguments"
    let args ← args.toArray.mapM fun (k, v) => do return (k, ← Value.fromJson? v)
    return .make name args

instance : ToJson Value := ⟨Value.toJson⟩
instance : FromJson Value := ⟨Value.fromJson?⟩

class Encode (α : Type u) where
  encode : α → Value
class Decode (α : Type u) where
  decode : Value → Except String α
export Encode (encode)
export Decode (decode)

instance : Encode Value := ⟨id⟩
instance : Decode Value := ⟨pure⟩
instance : Encode String := ⟨.str⟩
instance : Decode String := ⟨fun | .str s => pure s | _ => throw "expected a string"⟩
instance : Encode Int := ⟨.int⟩
instance : Decode Int := ⟨fun | .int n => pure n | _ => throw "expected an integer"⟩
instance : Encode Nat := ⟨fun n => .int n⟩
instance : Decode Nat := ⟨fun | .int (.ofNat n) => pure n | _ => throw "expected a natural number"⟩
instance [Encode α] : Encode (Array α) := ⟨fun xs => .seq (xs.map encode)⟩
instance [Decode α] : Decode (Array α) := ⟨fun | .seq xs => xs.mapM decode | _ => throw "expected a sequence"⟩
instance [Encode α] : Encode (List α) := ⟨fun xs => encode xs.toArray⟩
instance [Decode α] : Decode (List α) := ⟨fun v => Array.toList <$> decode v⟩

/-- One level of a type's structure. Numbers refer to other shapes in the same schema. -/
inductive Shape where
  | any | str | int | nat
  | seq (item : Nat)
  | sum (ctors : Array (String × Array (String × Nat)))
  deriving BEq, Inhabited, Repr, ToJson, FromJson, ToExpr

/-- A structural pattern, rooted at shape 0. Applications send it with a query. It is never stored.
`refined` means the type also has proof fields, which only the application's decoder can check. -/
structure Schema where
  shapes : Array Shape
  refined : Bool := false
  deriving BEq, Inhabited, Repr, ToJson, FromJson, ToExpr

/-- The elaborator computes the pattern at concrete call sites. Generic callers can take `[HasSchema α]`. -/
class HasSchema (α : Type) where
  schema : Schema

/-- The definition of structural matching. Every query uses it, and it always terminates. -/
def Schema.accepts (schema : Schema) (shape : Nat) (value : Value) : Bool :=
  match schema.shapes[shape]?, value with
  | some .any, _ => true
  | some .str, .str _ => true
  | some .int, .int _ => true
  | some .nat, .int n => decide (0 ≤ n)
  | some (.seq item), .seq items => items.attach.all fun ⟨v, _⟩ => schema.accepts item v
  | some (.sum ctors), .ctor name args =>
    match ctors.find? (·.1 == name) with
    | none => false
    | some (_, fields) => fields.map Prod.fst == args.map Prod.fst &&
        args.attach.all fun ⟨arg, _⟩ =>
          match fields.find? (·.1 == arg.1) with
          | none => false
          | some (_, next) => schema.accepts next arg.2
  | _, _ => false
termination_by sizeOf value
decreasing_by
  all_goals simp_wf
  · have := Array.sizeOf_lt_of_mem ‹_ ∈ items›; omega
  · have := Array.sizeOf_lt_of_mem ‹_ ∈ args›
    have : sizeOf arg.2 < sizeOf arg := by cases arg; simp; omega
    omega

/-- Decode structural matches. A value that fails a proof is not a value of a refined type, so leave it
out. For any other type, a failure means the codec and pattern disagree, which is an error. -/
def Schema.decodeMatches [Decode α] (schema : Schema) (values : Array Value) : Except String (Array α) := do
  let mut result := #[]
  for value in values do
    match decode value with
    | .ok a => result := result.push a
    | .error e => unless schema.refined do throw s!"a matching value could not be decoded: {e}"
  return result

/-- Deriving and schema computation must agree on the name of each constructor argument. -/
def argumentName (name : Name) (index : Nat) : String :=
  if name.hasMacroScopes || name.isAnonymous then toString index else name.toString (escape := false)

/-- Reject constructors whose stored argument names would be ambiguous. -/
def checkArgumentNames (ctor : Name) (names : Array String) : MetaM Unit := do
  unless names.toList.eraseDups.length == names.size do
    throwError "{ctor} has ambiguous argument names {names}. Give each argument a different name."

namespace SchemaElab
open Meta Elab Tactic

private structure BuilderState where
  shapes : Array (Expr × Shape) := #[]
  refined : Bool := false

private abbrev Builder := StateRefT BuilderState MetaM

private partial def visit (type : Expr) : Builder Nat := do
  let type ← withReducible <| whnf (← instantiateMVars type)
  if type.hasFVar || type.hasExprMVar then throwError "expected a closed type, got {type}"
  if let some i := (← get).shapes.findIdx? (·.1 == type) then return i
  let i := (← get).shapes.size
  if i ≥ 256 then throwError "the structure of {type} is too large or is not regular"
  modify fun s => { s with shapes := s.shapes.push (type, .any) }
  let shape ← shapeOf type
  modify fun s => { s with shapes := s.shapes.set! i (type, shape) }
  return i
where
  shapeOf (type : Expr) : Builder Shape := do
    let .const name levels := type.getAppFn | throwError "expected a data type, got {type}"
    let params := type.getAppArgs
    if name == ``Value then return .any
    if name == ``String then return .str
    if name == ``Int then return .int
    if name == ``Nat then return .nat
    if name == ``Array || name == ``List then return .seq (← visit params[0]!)
    let .inductInfo info ← getConstInfo name | throwError "expected a data type, got {type}"
    unless info.numIndices == 0 && params.size == info.numParams do
      throwError "indexed type {type} is not supported"
    let ctors ← info.ctors.toArray.mapM fun ctorName => do
      let ctor ← getConstInfoCtor ctorName
      let ctorType ← instantiateForall (ctor.instantiateTypeLevelParams levels) params
      let fields ← forallBoundedTelescope ctorType ctor.numFields fun xs _ => do
        let mut fields := #[]
        for h : j in [0:xs.size] do
          let decl ← xs[j].fvarId!.getDecl
          -- Proofs are not data. Decoders check them again.
          if ← isProp decl.type then modify fun s => { s with refined := true }
          else fields := fields.push (argumentName decl.userName j, ← visit decl.type)
        checkArgumentNames ctorName (fields.map Prod.fst)
        return fields
      return (ctorName.toString, fields.qsort fun a b => a.1 < b.1)
    return .sum ctors

elab "pudding_schema" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if let some inst ← synthInstance? target then
    goal.assign inst
    replaceMainGoal []
    return
  let .app _ type := target | throwError "expected HasSchema"
  let (_, state) ← (visit type).run {}
  let schema : Schema := ⟨state.shapes.map Prod.snd, state.refined⟩
  goal.assign (mkApp2 (mkConst ``HasSchema.mk) type (toExpr schema))
  replaceMainGoal []

end SchemaElab

/-- Encode a value and check that a query for its type would return it. -/
def toValue {α : Type} [Encode α] [Decode α] (value : α)
    (pattern : HasSchema α := by pudding_schema) : Except String Value := do
  let encoded := encode value
  unless encoded.canonical do throw "the encoder produced repeated or unordered argument names"
  unless pattern.schema.accepts 0 encoded do throw "the encoded value does not match its type's structure"
  let decoded : α ← (decode encoded).mapError (s!"the encoded value could not be decoded: {·}")
  unless encode decoded == encoded do throw "decoding and encoding again changed the value"
  return encoded

def schemaOf (α : Type) (pattern : HasSchema α := by pudding_schema) : Schema := pattern.schema

end PuddingDB
