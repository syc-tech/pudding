import PuddingDB.Query
import PuddingDB.Fixpoint

/-! A thin client, like SQL. It turns each condition into database lookups, and keeps no stored facts of
its own. Only facts derived by rules are held in memory while a query runs. -/

namespace PuddingDB.Datalog
open Lean Query

/-- Names a type, and the fields that its relation lists. The field `.` is the object itself. -/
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

private inductive Term where
  | var (name : String)
  | const (value : Value)

private def parseTerm (term : Json) : Except String Term :=
  match varName term, term with
  | some name, _ => .ok (.var name)
  | none, .str s => .ok (.const (.str (if s.startsWith "$$" then (s.drop 1).toString else s)))
  | none, _ => .const <$> Value.fromJson? term

/-- A relation starting with `.` follows that path from an object, as in `.title($movie, $title)`. -/
private def isPath (relation : String) : Bool := relation.startsWith "."

/-- Check names, sizes and fields before running anything. -/
private def validate (p : Program) (aliases : Aliases) : Except String (Std.HashMap String Nat) := do
  let mut arities : Std.HashMap String Nat := {}
  for s in p.sources do
    unless !s.relation.isEmpty && !isPath s.relation && !arities.contains s.relation &&
        s.fields.all (fun f => f == "." || validField f) && (s.fields.filter (· == ".")).size ≤ 1 do
      throw "Invalid source declaration"
    let schema ← resolveType aliases s.type
    for f in s.fields do
      unless f == "." || hasPath schema f do throw s!"Not every {s.type} has the field {f}"
    arities := arities.insert s.relation s.fields.size
  for r in p.rules do
    if r.head.relation.isEmpty || isPath r.head.relation then throw "Invalid rule head"
    if p.sources.any (·.relation == r.head.relation) then throw "Rule head shadows a source"
    if (arities.get? r.head.relation).any (· != r.head.terms.size) then throw "Inconsistent head arity"
    arities := arities.insert r.head.relation r.head.terms.size
  let arity := fun (relation : String) =>
    if isPath relation then (if validField relation then some 2 else none) else arities.get? relation
  for r in p.rules do
    for a in r.body do
      unless arity a.relation == some a.terms.size do throw s!"Unknown relation or wrong arity: {a.relation}"
    unless (vars r.head).all (r.body.flatMap vars).contains do throw "Unbound head variable"
  unless (arity p.output).isSome do throw "Unknown output relation"
  return arities

/-- Everything needed to turn conditions into lookups, and hashes back into values. -/
private structure Context where
  types : Array String
  derived : Std.HashMap String Nat
  sources : Array Source

private structure Names where
  constants : Std.HashMap Nat Value := {}
  edges : Std.HashMap Nat String := {}
  fresh : Nat := 0

private abbrev Compile := ReaderT Context (StateT Names (Except String))

private def freshVar : Compile Fixpoint.Term :=
  modifyGet fun s => (.var s.fresh, { s with fresh := s.fresh + 1 })

private def compileTerm (names : List String) (term : Json) : Compile Fixpoint.Term := do
  match ← parseTerm term with
  | .var name => return .var (names.idxOf name)
  | .const value =>
    let h := View.hashOf value
    modify fun s => { s with constants := s.constants.insert h value }
    return .const h

/-- Follow a path with one triple lookup for each edge. -/
private def followPath (parent : Fixpoint.Term) (target : Fixpoint.Term) : List String → Compile (List Fixpoint.Atom)
  | [] => return []
  | key :: keys => do
    let edge := Merkle.atomHash ⟨.arg, key⟩
    modify fun s => { s with edges := s.edges.insert edge ("." ++ key) }
    let child ← if keys.isEmpty then pure target else freshVar
    return ⟨0, [parent, .const edge, child]⟩ :: (← followPath child target keys)

private def keysOf (path : String) : List String := (path.drop 1).toString.splitOn "."

/-- Turn one condition into lookups. Only conditions on derived relations read anything else. -/
private def compileAtom (names : List String) (a : Atom) : Compile (List Fixpoint.Atom) := do
  let terms ← a.terms.mapM (compileTerm names)
  let ctx ← read
  if isPath a.relation then return ← followPath terms[0]! terms[1]! (keysOf a.relation)
  let some s := ctx.sources.find? (·.relation == a.relation)
    | return [⟨ctx.derived.getD a.relation 0, terms.toList⟩]
  let fields := s.fields.zip terms
  let object ← match fields.find? (·.1 == ".") with
    | some (_, term) => pure term
    | none => freshVar
  let mut atoms := [⟨ctx.types.idxOf s.type + 1, [object]⟩]
  for (path, term) in fields do
    unless path == "." do atoms := atoms ++ (← followPath object term (keysOf path))
  return atoms

/-- Do the lookups with the fewest unknown parts first. This changes only the order of the work. -/
private def joinOrder (body : List Fixpoint.Atom) : List Fixpoint.Atom := Id.run do
  let varsOf := fun (a : Fixpoint.Atom) => a.args.filterMap fun | .var x => some x | .const _ => none
  let mut pending := body.toArray
  let mut order := #[]
  let mut bound : Std.HashSet Nat := {}
  for _ in body do
    let known := bound
    let score := fun (a : Fixpoint.Atom) => a.args.length - ((varsOf a).filter (!known.contains ·)).length
    let mut best := 0
    for i in [1:pending.size] do
      if score pending[i]! > score pending[best]! then best := i
    let atom := pending[best]!
    order := order.push atom
    bound := bound.insertMany (varsOf atom)
    pending := pending.eraseIdx! best
  return order.toList

private def compileRule (head : Nat) (r : Rule) : Compile (Fixpoint.Rule × List String) := do
  let names := (r.body.flatMap vars).toList.eraseDups
  modify fun s => { s with fresh := names.length }
  let body ← r.body.toList.mapM (compileAtom names)
  return (⟨⟨head, ← r.head.terms.toList.mapM (compileTerm names)⟩, joinOrder body.flatten⟩, names)

/-- Describe the lookups in a rule, for explain. -/
private def describe (ctx : Context) (n : Names) (names : List String) (a : Fixpoint.Atom) : String :=
  let term := fun
    | .var x => names.getD x s!"$_{x}"
    | .const h => (n.edges.get? h).getD (((n.constants.get? h).map fun v => (toJson v).compress).getD "?")
  let args := ", ".intercalate (a.args.map term)
  if a.rel == 0 then s!"find ({args})"
  else if a.rel ≤ ctx.types.size then s!"{args} is {ctx.types[a.rel - 1]!}"
  else s!"{((ctx.derived.toList.find? (·.2 == a.rel)).map Prod.fst).getD "output"}({args})"

/-- Positive programs always finish. An optional limit stops long runs with an error and never returns
part of an answer. -/
def run (p : Program) (aliases : Aliases) (view : View) (mode : Mode)
    (limit : Option Nat := none) : IO (Except String Json) := do
  let start ← IO.monoNanosNow
  let compiled : Except String _ := do
    let arities ← validate p aliases
    let types := (p.sources.map (·.type)).toList.eraseDups.toArray
    let heads := (p.rules.map (·.head.relation)).toList.eraseDups
    let derived := Std.HashMap.ofList (heads.zipIdx.map fun (name, i) => (name, types.size + 1 + i))
    let ctx : Context := ⟨types, derived, p.sources⟩
    -- If the output is stored, add a rule that selects it.
    let output := (derived.get? p.output).getD (types.size + 1 + heads.length)
    let terms := (Array.range ((arities.get? p.output).getD 2)).map fun i => toJson s!"${i}"
    let select : List (Nat × Rule) :=
      if derived.contains p.output then [] else [(output, ⟨⟨p.output, terms⟩, #[⟨p.output, terms⟩]⟩)]
    let rules := p.rules.toList.map (fun r => (derived.getD r.head.relation 0, r)) ++ select
    let (rules, names) ← ((rules.mapM fun (head, r) => compileRule head r).run ctx).run {}
    let schemas ← types.mapM (resolveType aliases)
    return (ctx, rules, names, schemas, output)
  match compiled with
  | .error e => return .error e
  | .ok (ctx, rules, names, schemas, output) =>
    let plan := Json.mkObj [("operator", "checkedFixpoint"), ("rules", toJson (rules.map fun (r, vars) =>
      Json.mkObj [("head", toJson (describe ctx names vars r.head)),
        ("lookups", toJson (r.body.map (describe ctx names vars)))]))]
    if mode == .explain then return .ok (Json.mkObj [("plan", plan)])
    let source := Stored.source view.graph.get (schemas.map view.selectHashes)
    let result : Except String (Array Json × Nat) := do
      let (facts, work) ← Fixpoint.solve (rules.map Prod.fst) source limit
      let mut rows := #[]
      for f in facts.val do
        if f.rel == output then
          let row ← f.args.mapM fun h =>
            match view.values.get? h <|> names.constants.get? h with
            | some value => Except.ok (toJson value)
            | none => .error "a result is not a value"
          rows := rows.push (Json.arr row.toArray)
      return (rows, work)
    let elapsed := (← IO.monoNanosNow) - start
    return result.map fun (rows, work) =>
      if mode == .execute then Json.mkObj [("rows", toJson rows)]
      else Json.mkObj [("plan", plan), ("rows", toJson rows), ("returned", toJson rows.size),
        ("steps", toJson work), ("elapsedNs", toJson elapsed)]

end PuddingDB.Datalog
