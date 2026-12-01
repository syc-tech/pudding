import Lean

namespace PuddingDB
open Lean

/-- A literal, a sequence, or a data constructor applied to named arguments. No type is recorded. -/
inductive Value where
  | str (value : String)
  | int (value : Int)
  | seq (items : Array Value)
  | ctor (name : String) (args : Array (String × Value))
  deriving BEq, Hashable, Inhabited, Repr

/-- Arguments form a named set, so equal applications have one canonical order. -/
def Value.make (name : String) (args : Array (String × Value)) : Value :=
  .ctor name (args.foldl (fun m (k, v) => m.insert k v) (∅ : Std.TreeMap String Value)).toArray

/-- The arguments in the requested order, if the constructor and its argument names match exactly. -/
def Value.fields? (value : Value) (name : String) (names : Array String) : Option (Array Value) := do
  let .ctor actual args := value | none
  guard (actual == name && args.size == names.size)
  names.mapM fun key => (args.find? (·.1 == key)).map Prod.snd

/-- The triple predicate naming a node's constructor. Lean argument names cannot clash with it. -/
def headPredicate := "@"
/-- The head of a sequence node. This is not a valid constructor name. -/
def seqHead := "[]"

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
    if name.isEmpty || name == seqHead then throw "invalid constructor name"
    let args ← args.toArray.mapM fun (k, v) => do
      if k.isEmpty || k == headPredicate then throw "invalid argument name"
      return (k, ← Value.fromJson? v)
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

/-- A structural pattern, rooted at shape 0. Applications send it with a query. It is never stored. -/
structure Schema where
  shapes : Array Shape
  deriving BEq, Inhabited, Repr, ToJson, FromJson, ToExpr

/-- The elaborator computes the pattern at concrete call sites. Generic callers can take `[HasSchema α]`. -/
class HasSchema (α : Type) where
  schema : Schema

/-- Deriving and schema computation must agree on the predicate for each constructor argument. -/
def argumentName (name : Name) (index : Nat) : String :=
  if name.hasMacroScopes || name.isAnonymous then toString index else name.toString (escape := false)

namespace SchemaElab
open Meta Elab Tactic

private abbrev Builder := StateRefT (Array (Expr × Shape)) MetaM

private partial def visit (type : Expr) : Builder Nat := do
  let type ← withReducible <| whnf (← instantiateMVars type)
  if type.hasFVar || type.hasExprMVar then throwError "expected a closed type, got {type}"
  if let some i := (← get).findIdx? (·.1 == type) then return i
  let i := (← get).size
  if i ≥ 256 then throwError "the structure of {type} is too large or is not regular"
  modify (·.push (type, .any))
  let shape ← shapeOf type
  modify fun shapes => shapes.set! i (type, shape)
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
          unless ← isProp decl.type do
            fields := fields.push (argumentName decl.userName j, ← visit decl.type)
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
  let (_, shapes) ← (visit type).run #[]
  let schema : Schema := ⟨shapes.map Prod.snd⟩
  goal.assign (mkApp2 (mkConst ``HasSchema.mk) type (toExpr schema))
  replaceMainGoal []

end SchemaElab

def schemaOf (α : Type) (pattern : HasSchema α := by pudding_schema) : Schema := pattern.schema

end PuddingDB
