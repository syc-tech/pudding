import PuddingDB.History
import PuddingDB.Wire

namespace PuddingDB.Query
open Lean History

/-- Names used in a query, each bound by the application to a structural pattern. -/
abbrev Aliases := List (String × Schema)

def resolveType (aliases : Aliases) (name : String) : Except String Schema :=
  match aliases.lookup name with
  | some schema =>
    if schema.refined then .error s!"{name} has proof fields, which the server cannot check. Use find in the application."
    else .ok schema
  | none => .error s!"Bind {name} to a Lean type on the client"

def field (row : Value) (path : String) : Except String Value :=
  ((path.drop 1).toString.splitOn ".").foldlM (init := row) fun value key =>
    match value with
    | .ctor _ args => match args.find? (·.1 == key) with
      | some (_, v) => .ok v
      | none => .error s!"Missing field {key}"
    | _ => .error s!"Missing field {key}"

/-- Whether every value of a type has this path. It is checked before the query runs, so a misspelled
field is an error, even if there is no data. -/
def hasPath (schema : Schema) (path : String) : Bool := Id.run do
  let mut shapes := [0]
  for key in (path.drop 1).toString.splitOn "." do
    let mut next := []
    for shape in shapes do
      let some (Shape.sum ctors) := schema.shapes[shape]? | return false
      for (_, fields) in ctors do
        let some (_, child) := fields.find? (·.1 == key) | return false
        next := child :: next
    shapes := next.eraseDups
  return true

def validField (s : String) := s.startsWith "." &&
  ((s.drop 1).toString.splitOn ".").all (fun k => !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '_'))

inductive Mode where
  | execute | explain | analyze
  deriving ToJson, FromJson, BEq

structure Filter where
  path : String
  op : String
  value : Value

structure Plan where
  name : String
  schema : Schema
  fields : List String
  filters : List Filter
  order : Option (String × Bool)

private def tokens (s : String) : List String := Id.run do
  let mut result := #[]
  let mut word := ""
  let mut operator := false
  for c in s.toList do
    let isOp := "=!<>".contains c
    if c.isWhitespace || c == ',' || operator != isOp then
      if !word.isEmpty then result := result.push word
      word := ""
    operator := isOp
    if c == ',' then result := result.push ","
    else if !c.isWhitespace then word := word.push c
  if !word.isEmpty then result := result.push word
  return result.toList

private def fields (xs : List String) : Except String (List String) := do
  if xs == ["*"] then return []
  let rec loop : List String → Except String (List String)
    | [s] => if validField s then .ok [s] else .error "Expected .field"
    | s :: "," :: rest => do
      unless validField s do throw "Expected .field"
      return s :: (← loop rest)
    | _ => .error "Expected comma-separated .fields"
  let fs ← loop xs
  unless fs.eraseDups == fs do throw "Duplicate projection"
  return fs

private def filters (xs : List String) (params : Json) : Except String (List Filter) := do
  match xs with
  | path :: op :: rhs :: rest =>
    unless validField path && ["=", "!=", "<", "<=", ">", ">="].contains op do throw "Invalid WHERE predicate"
    let value ← Value.fromJson? (← if rhs.startsWith "$" then params.getObjVal? (rhs.drop 1).toString
      else Wire.parseJson rhs)
    let f : Filter := ⟨path, op, value⟩
    if rest.isEmpty then return [f]
    let andWord :: tail := rest | throw "Expected AND"
    unless andWord.toLower == "and" do throw "Expected AND"
    return f :: (← filters tail params)
  | _ => throw "Expected .field operator value"

def plan (sql : String) (params : Json) (aliases : Aliases := []) : Except String Plan := do
  let select :: rest := tokens sql | throw "Expected SELECT"
  unless select.toLower == "select" do throw "Expected SELECT"
  let projection := rest.takeWhile (fun s => s.toLower != "from")
  let "from" :: _ := (rest.drop projection.length).map String.toLower | throw "Expected FROM"
  let after := rest.drop (projection.length+1)
  let source := after.takeWhile (fun s => !["where","order"].contains s.toLower)
  if source.isEmpty then throw "Missing source type"
  let name := String.intercalate " " source
  let tail := after.drop source.length
  let predicate := tail.takeWhile (fun s => s.toLower != "order")
  let predicates ← match predicate with
    | [] => pure []
    | w :: ps => if w.toLower == "where" then filters ps params else throw "Expected WHERE"
  let order ← match tail.drop predicate.length with
    | [] => pure none
    | o :: b :: path :: dir => do
      unless o.toLower == "order" && b.toLower == "by" && validField path do throw "Expected ORDER BY .field"
      let d := dir.map String.toLower
      unless d.isEmpty || d == ["asc"] || d == ["desc"] do throw "Invalid sort direction"
      pure (some (path, d == ["desc"]))
    | _ => throw "Incomplete ORDER BY"
  return ⟨name, ← resolveType aliases name, ← fields projection, predicates, order⟩

private def cmp (a b : Value) : Except String Ordering :=
  match a, b with
  | .int x, .int y => pure (compare x y)
  | .str x, .str y => pure (compare x y)
  | _, _ => throw "Ordered comparisons require two integers or two strings"

private def matchesFilter (row : Value) (f : Filter) : Except String Bool := do
  let v ← field row f.path
  if f.op == "=" then return v == f.value
  if f.op == "!=" then return v != f.value
  let ord ← cmp v f.value
  return match f.op with
    | "<" => ord == .lt
    | "<=" => ord != .gt
    | ">" => ord == .gt
    | _ => ord != .lt

def run (p : Plan) (view : View) (mode : Mode) : IO (Except String Json) := do
  let start ← IO.monoNanosNow
  let mut ops := #[Json.mkObj [("match", toJson p.name)]]
  for f in p.filters do ops := ops.push (Json.mkObj [("filter", toJson f.path), ("op", toJson f.op)])
  if let some (path, desc) := p.order then ops := ops.push (Json.mkObj [("sort", toJson path), ("descending", toJson desc)])
  ops := ops.push (Json.mkObj [("project", toJson p.fields)])
  if mode == .explain then return .ok (Json.mkObj [("plan", .arr ops)])
  let input := view.select p.schema
  let result : Except String (Array Json) := do
    let mut rows ← input.filterM (fun row => p.filters.allM (matchesFilter row))
    if let some (path, desc) := p.order then
      let keyed ← rows.mapM fun row => do return (← field row path, row)
      if let some (first, _) := keyed[0]? then
        for (v, _) in keyed do discard (cmp first v)
      rows := (keyed.toList.mergeSort (fun a b =>
        let ord := (cmp a.1 b.1).toOption.getD .eq
        if desc then ord != .lt else ord != .gt)).toArray.map Prod.snd
    if p.fields.isEmpty then return rows.map toJson
    rows.mapM fun row => do
      return Json.mkObj (← p.fields.mapM fun f => do return ((f.drop 1).toString, toJson (← field row f)))
  let elapsed := (← IO.monoNanosNow) - start
  return result.map fun rows =>
    if mode == .execute then Json.mkObj [("rows", .arr rows)]
    else Json.mkObj [("plan", .arr ops), ("rows", .arr rows), ("scanned", toJson input.size),
      ("returned", toJson rows.size), ("elapsedNs", toJson elapsed)]

end PuddingDB.Query
