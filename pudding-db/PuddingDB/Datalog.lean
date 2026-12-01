import PuddingDB.Query
import PuddingDB.Fixpoint

namespace PuddingDB.Datalog
open Lean History Query

structure Source where
  relation : String
  type : String
  fields : Array String
  deriving FromJson, ToJson

/-- Strings beginning with one $ are variables. Other terms are constants. For a constant string that
begins with $, double the first $. -/
structure Atom where
  relation : String
  terms : Array Json
  deriving FromJson, ToJson, Inhabited

structure Rule where
  head : Atom
  body : Array Atom
  deriving FromJson, ToJson

structure Program where
  sources : Array Source
  rules : Array Rule
  output : String
  deriving FromJson, ToJson

private def varName : Json → Option String
  | .str s => if s.startsWith "$" && !s.startsWith "$$" && s.length > 1 then some s else none
  | _ => none

private def vars (a : Atom) := a.terms.filterMap varName

/-- Prefer atoms which can use constants or variables bound by earlier joins. -/
private def joinOrder (body : Array Atom) : Array Atom := Id.run do
  let mut pending := body
  let mut order := #[]
  let mut bound : Array String := #[]
  for _ in [:body.size] do
    let score := fun (a : Atom) => a.terms.size - ((vars a).filter (!bound.contains ·)).size
    let mut idx := 0
    for i in [1:pending.size] do
      if score pending[i]! > score pending[idx]! then idx := i
    let atom := pending[idx]!
    order := order.push atom
    bound := bound ++ vars atom
    pending := pending.eraseIdx! idx
  return order

private inductive Term where
  | var (name : String)
  | const (value : Value)

private def parseTerm (term : Json) : Except String Term :=
  match varName term, term with
  | some name, _ => .ok (.var name)
  | none, .str s => .ok (.const (.str (if s.startsWith "$$" then (s.drop 1).toString else s)))
  | none, _ => .const <$> Value.fromJson? term

private def compile (p : Program) : Except String (Array Rule) := do
  let mut arities : Std.HashMap String Nat := {}
  for s in p.sources do
    unless !s.relation.isEmpty && !arities.contains s.relation && s.fields.all validField do
      throw "Invalid source declaration"
    arities := arities.insert s.relation s.fields.size
  for r in p.rules do
    if p.sources.any (·.relation == r.head.relation) then throw "Rule head shadows a source"
    if (arities.get? r.head.relation).any (· != r.head.terms.size) then throw "Inconsistent head arity"
    arities := arities.insert r.head.relation r.head.terms.size
  unless arities.contains p.output do throw "Unknown output relation"
  p.rules.mapM fun r => do
    for a in r.body do
      unless arities.get? a.relation == some a.terms.size do throw s!"Unknown relation or wrong arity: {a.relation}"
    let bound := r.body.flatMap vars
    unless (vars r.head).all bound.contains do throw "Unbound head variable"
    return { r with body := joinOrder r.body }

/-- The proved solver works on numbers, so give each distinct value and relation name its own number. -/
private structure Symbols where
  ids : Std.HashMap Value Nat := {}
  values : Array Value := #[]

private abbrev Numbering := StateT Symbols (Except String)

private def number (value : Value) : Numbering Nat := do
  if let some id := (← get).ids[value]? then return id
  modifyGet fun s => (s.values.size, ⟨s.ids.insert value s.values.size, s.values.push value⟩)

private def numberAtom (names : List String) (a : Atom) : Numbering Fixpoint.Atom := do
  let args ← a.terms.toList.mapM fun term => do
    match ← parseTerm term with
    | .var name => return .var (names.idxOf name)
    | .const value => return .const (← number value)
  return ⟨← number (.str a.relation), args⟩

private def numberRule (r : Rule) : Numbering Fixpoint.Rule := do
  let names := (r.body.flatMap vars).toList.eraseDups
  return ⟨← numberAtom names r.head, ← r.body.toList.mapM (numberAtom names)⟩

private def sourceFacts (p : Program) (aliases : Aliases) (source : Query.Source) : Numbering (List Fixpoint.Fact) := do
  let mut facts := []
  for s in p.sources do
    let relation ← number (.str s.relation)
    for row in source (← resolveType aliases s.type) do
      let args ← s.fields.toList.mapM fun path => do number (← field row path)
      facts := ⟨relation, args⟩ :: facts
  return facts

private def evaluate (p : Program) (rules : Array Rule) (aliases : Aliases) (source : Query.Source)
    (limit : Option Nat) : Except String (Array (Array Value) × Nat) := do
  let numbering : Numbering (List Fixpoint.Rule × List Fixpoint.Fact × Nat) := do
    return (← rules.toList.mapM numberRule, ← sourceFacts p aliases source, ← number (.str p.output))
  let ((rules, facts, output), symbols) ← numbering.run {}
  let (result, work) ← Fixpoint.solve rules facts limit
  let rows := result.val.fold (init := #[]) fun rows f =>
    if f.rel == output then rows.push (f.args.toArray.map (symbols.values[·]!)) else rows
  return (rows, work)

/-- Positive programs always finish. An optional limit stops long runs with an error and never returns
part of an answer. -/
def run (p : Program) (aliases : Aliases) (source : Query.Source) (mode : Mode)
    (limit : Option Nat := none) : IO (Except String Json) := do
  let .ok rules := compile p | return (compile p).map fun _ => Json.null
  let plan := Json.mkObj [("operator", "checkedFixpoint"), ("scans", toJson p.sources),
    ("rules", toJson rules), ("output", toJson p.output)]
  if mode == .explain then return .ok (Json.mkObj [("plan", plan)])
  let start ← IO.monoNanosNow
  match evaluate p rules aliases source limit with
  | .error e => return .error e
  | .ok (rows, work) =>
    let elapsed := (← IO.monoNanosNow) - start
    if mode == .execute then return .ok (Json.mkObj [("rows", toJson rows)])
    return .ok (Json.mkObj [("plan", plan), ("rows", toJson rows), ("returned", toJson rows.size),
      ("steps", toJson work), ("elapsedNs", toJson elapsed)])

end PuddingDB.Datalog
