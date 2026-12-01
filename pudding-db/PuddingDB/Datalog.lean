import PuddingDB.Query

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

/-- A rule whose constants are values, so that equality does not depend on their JSON spelling. -/
private structure Compiled where
  relation : String
  head : Array Term
  body : Array (String × Array Term)

private def compileRule (r : Rule) : Except String Compiled := do
  return ⟨r.head.relation, ← r.head.terms.mapM parseTerm,
    ← r.body.mapM fun a => do return (a.relation, ← a.terms.mapM parseTerm)⟩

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

private abbrev Tuple := Array Value
private abbrev Binding := Std.HashMap String Value
private abbrev Relations := Std.HashMap String (Std.HashSet Tuple)

private def unify (terms : Array Term) (tuple : Tuple) (binding : Binding) : Option Binding := do
  let mut env := binding
  for (term, value) in terms.zip tuple do
    match term with
    | .const known => guard (known == value)
    | .var name => match env.get? name with
      | some old => guard (old == value)
      | none => env := env.insert name value
  return env

private structure Evaluation where
  rows : Array Tuple
  rounds : Nat
  comparisons : Nat

private def evaluate (p : Program) (rules : Array Compiled) (aliases : Aliases) (source : Query.Source) :
    Except String Evaluation := do
  let mut rels : Relations := {}
  for s in p.sources do
    let mut tuples : Std.HashSet Tuple := {}
    for row in source (← resolveType aliases s.type) do
      tuples := tuples.insert (← s.fields.mapM (field row))
    rels := rels.insert s.relation tuples
  let mut comparisons := 0
  let mut rounds := 0
  repeat
    let mut changed := false
    rounds := rounds + 1
    for r in rules do
      let mut bindings : Array Binding := #[{}]
      for (relation, terms) in r.body do
        let mut next := #[]
        let tuples := rels.getD relation {}
        for env in bindings do
          for tuple in tuples do
            comparisons := comparisons + 1
            if comparisons > 500000 then throw "Datalog join work limit exceeded"
            if let some b := unify terms tuple env then
              next := next.push b
              if next.size > 20000 then throw "Datalog intermediate row limit exceeded"
        bindings := next
      let mut out := rels.getD r.relation {}
      for env in bindings do
        let tuple ← r.head.mapM fun
          | .const value => pure value
          | .var name => (env.get? name).elim (throw "Unbound head variable") pure
        unless out.contains tuple do
          out := out.insert tuple
          changed := true
      rels := rels.insert r.relation out
    unless changed do break
  return ⟨(rels.getD p.output {}).toArray, rounds, comparisons⟩

def run (p : Program) (aliases : Aliases) (source : Query.Source) (mode : Mode) : IO (Except String Json) := do
  let .ok rules := compile p | return (compile p).map fun _ => Json.null
  let plan := Json.mkObj [("operator", "positiveFixpoint"), ("scans", toJson p.sources),
    ("rules", toJson rules), ("output", toJson p.output)]
  if mode == .explain then return .ok (Json.mkObj [("plan", plan)])
  let start ← IO.monoNanosNow
  let result := rules.mapM compileRule >>= fun compiled => evaluate p compiled aliases source
  let elapsed := (← IO.monoNanosNow) - start
  return result.map fun e =>
    if mode == .execute then Json.mkObj [("rows", toJson e.rows)]
    else Json.mkObj [("plan", plan), ("rows", toJson e.rows), ("returned", toJson e.rows.size),
      ("rounds", toJson e.rounds), ("tupleComparisons", toJson e.comparisons), ("elapsedNs", toJson elapsed)]

end PuddingDB.Datalog
