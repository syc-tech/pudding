import PuddingDB.Instances

open Lean
namespace PuddingDB

/-- Objects in this scope are readable by every account. Applications choose all other scopes. -/
def publicScope := "public"

/-- A literal or a reference to an interned node. -/
inductive Ref where
  | str (value : String)
  | int (value : Int)
  | node (id : Nat)
  deriving BEq, Hashable, Inhabited, Repr

instance : ToJson Ref where
  toJson
    | .str s => .str s
    | .int n => toJson n
    | .node id => toJson #[id]

instance : FromJson Ref where
  fromJson?
    | .str s => return .str s
    | .arr #[id] => return .node (← fromJson? id)
    | j => return .int (← fromJson? j)

/-- A node's constructor head, a named argument, or a sequence position. These are separate kinds of
data, so no argument name is reserved. -/
inductive Predicate where
  | head
  | arg (name : String)
  | item (index : Nat)
  deriving BEq, Hashable, Inhabited, Repr

/-- Only head triples contain a constructor or the sequence marker. -/
inductive Object where
  | ctor (name : String)
  | seq
  | ref (value : Ref)
  deriving BEq, Hashable, Inhabited, Repr

structure Triple where
  subject : Nat
  predicate : Predicate
  object : Object
  deriving BEq, Hashable, Inhabited, Repr

/-- Head predicates are `null`, names are strings and positions are numbers. A sequence head is `[]`. -/
instance : ToJson Triple where
  toJson t :=
    let predicate := match t.predicate with
      | .head => Json.null
      | .arg name => .str name
      | .item i => toJson i
    let object := match t.object with
      | .ctor name => Json.str name
      | .seq => .arr #[]
      | .ref r => toJson r
    .arr #[toJson t.subject, predicate, object]

instance : FromJson Triple where
  fromJson?
    | .arr #[s, .null, .str name] => return ⟨← fromJson? s, .head, .ctor name⟩
    | .arr #[s, .null, .arr #[]] => return ⟨← fromJson? s, .head, .seq⟩
    | .arr #[_, .null, _] => throw "invalid constructor head"
    | .arr #[s, .str name, o] => return ⟨← fromJson? s, .arg name, .ref (← fromJson? o)⟩
    | .arr #[s, i, o] => return ⟨← fromJson? s, .item (← fromJson? i), .ref (← fromJson? o)⟩
    | _ => throw "expected a triple"

/-- All triples with one subject. Equal nodes are stored once, so a subject ID identifies a structure. -/
private inductive Node where
  | seq (items : Array Ref)
  | ctor (name : String) (args : Array (String × Ref))
  deriving BEq, Hashable, Inhabited

private def Node.children : Node → Array Ref
  | .seq items => items
  | .ctor _ args => args.map Prod.snd

private def Node.triples (node : Node) (id : Nat) : Array Triple :=
  match node with
  | .seq items => #[⟨id, .head, .seq⟩] ++ items.mapIdx fun i r => ⟨id, .item i, .ref r⟩
  | .ctor name args => #[⟨id, .head, .ctor name⟩] ++ args.map fun (k, r) => ⟨id, .arg k, .ref r⟩

/-- The current roots of one scope, in insertion order. -/
private structure Roots where
  next : Nat := 0
  order : Std.TreeMap Nat Ref := {}
  position : Std.HashMap Ref Nat := {}

private def Roots.add (r : Roots) (ref : Ref) : Roots :=
  if r.position.contains ref then r
  else { next := r.next + 1, order := r.order.insert r.next ref, position := r.position.insert ref r.next }

private def Roots.remove (r : Roots) (ref : Ref) : Roots :=
  match r.position[ref]? with
  | none => r
  | some i => { r with order := r.order.erase i, position := r.position.erase ref }

structure Store where
  private mk ::
  private nodes : Array Node
  private index : Std.HashMap Node Nat
  private values : Array Value
  private rootSets : Std.TreeMap String Roots

def Store.empty : Store := ⟨#[], {}, #[], {}⟩
def Store.nodeCount (s : Store) := s.nodes.size
def Store.isEmpty (s : Store) := s.rootSets.isEmpty
def Store.scopes (s : Store) : Array String := s.rootSets.keysArray

private def Store.resolve (s : Store) : Ref → Value
  | .str x => .str x
  | .int n => .int n
  | .node id => s.values[id]!

private def Store.addNode (s : Store) (node : Node) : Ref × Store :=
  if let some id := s.index[node]? then (.node id, s)
  else
    let id := s.nodes.size
    -- Keep the in-memory graph shared just like the on-disk graph.
    let value := match node with
      | .seq items => Value.seq (items.map s.resolve)
      | .ctor name args => Value.ctor name (args.map fun (k, r) => (k, s.resolve r))
    (.node id, { s with nodes := s.nodes.push node, index := s.index.insert node id,
                        values := s.values.push value })

private partial def Store.intern (s : Store) : Value → Ref × Store
  | .str x => (.str x, s)
  | .int n => (.int n, s)
  | .seq items => Id.run do
    let mut s := s
    let mut refs := #[]
    for item in items do
      let (ref, next) := s.intern item
      s := next
      refs := refs.push ref
    return s.addNode (.seq refs)
  | .ctor name args => Id.run do
    let mut s := s
    let mut refs := #[]
    for (key, arg) in args do
      let (ref, next) := s.intern arg
      s := next
      refs := refs.push (key, ref)
    return s.addNode (.ctor name refs)

/-- Find an existing structure without adding nodes. -/
private partial def Store.find? (s : Store) : Value → Option Ref
  | .str x => some (.str x)
  | .int n => some (.int n)
  | .seq items => do return .node (← s.index[Node.seq (← items.mapM s.find?)]?)
  | .ctor name args => do
    let refs ← args.mapM fun (key, arg) => do return (key, ← s.find? arg)
    return .node (← s.index[Node.ctor name refs]?)

private def Store.addRoot (s : Store) (scope : String) (ref : Ref) : Store :=
  { s with rootSets := s.rootSets.alter scope fun roots => some ((roots.getD {}).add ref) }

/-- Insert a raw value. Reject values that are not in canonical form, so that nothing is changed. -/
def Store.insertValue (s : Store) (scope : String) (value : Value) : Except String Store := do
  unless value.canonical do throw "argument names must be in ascending order, with no repeats"
  let (ref, s) := s.intern value
  return s.addRoot scope ref

/-- Remove a root. Structures shared with other roots remain available through them. -/
def Store.eraseValue (s : Store) (scope : String) (value : Value) : Store :=
  match s.find? value with
  | none => s
  | some ref => { s with rootSets := s.rootSets.alter scope fun roots => do
      let next := (← roots).remove ref
      if next.order.isEmpty then none else some next }

/-- Insert a value, after checking that a query for its type would return it. -/
def Store.insert {α : Type} [Encode α] [Decode α] (s : Store) (value : α) (scope := "main")
    (pattern : HasSchema α := by pudding_schema) : Except String Store := do
  s.insertValue scope (← toValue value pattern)

def Store.contains (s : Store) (scope : String) (value : Value) : Bool :=
  match s.rootSets.get? scope, s.find? value with
  | some roots, some ref => roots.position.contains ref
  | _, _ => false

/-- Replace a scope's roots, keeping the given order. Repeated values are an error. -/
def Store.setRoots (s : Store) (scope : String) (values : Array Value) : Except String Store := do
  let mut next := { s with rootSets := s.rootSets.erase scope }
  for value in values do
    if next.contains scope value then throw s!"repeated root in scope {scope}"
    next ← next.insertValue scope value
  return next

/-- Rename scopes with a one-to-one function, dropping any scope that maps to `none`. -/
def Store.mapScopes (s : Store) (rename : String → Option String) : Store :=
  { s with rootSets := s.rootSets.foldl (init := {}) fun sets scope roots =>
      match rename scope with
      | some name => sets.insert name roots
      | none => sets }

/-- The values explicitly inserted into a scope, in insertion order. -/
def Store.roots (s : Store) (scope : String) : Array Value :=
  ((s.rootSets.get? scope).getD {}).order.valuesArray.map s.resolve

/-- Every distinct object reachable from the visible scopes. Literals come first, then nodes by ID. -/
private def Store.objects (s : Store) (visible : String → Bool) : Array Ref := Id.run do
  let mut seen : Std.HashSet Ref := {}
  let mut literals := #[]
  let mut ids := #[]
  let mut pending := #[]
  for (scope, roots) in s.rootSets do
    if visible scope then pending := pending ++ roots.order.valuesArray
  while !pending.isEmpty do
    let ref := pending.back!
    pending := pending.pop
    unless seen.contains ref do
      seen := seen.insert ref
      match ref with
      | .node id =>
        ids := ids.push id
        pending := pending ++ s.nodes[id]!.children
      | _ => literals := literals.push ref
  return literals ++ (ids.qsort (· < ·)).map Ref.node

/-- Every visible object whose whole structure matches a pattern. -/
def Store.select (s : Store) (schema : Schema) (visible : String → Bool := fun _ => true) : Array Value :=
  ((s.objects visible).map s.resolve).filter (schema.accepts 0)

/-- Turn an application type into a pattern, match every object in a scope, and decode the results. -/
def Store.query (s : Store) (α : Type) [Decode α] (scope := "main")
    (pattern : HasSchema α := by pudding_schema) : Except String (Array α) :=
  pattern.schema.decodeMatches (s.select pattern.schema (· == scope))

/-! ### Triples -/

/-- Three orderings cover all eight combinations of bound positions. Build an index for repeated
lookups. It is derived from the triples and is never saved. -/
structure TripleIndex where
  private mk ::
  private spo : Std.HashMap Nat (Array Triple)
  private pos : Std.HashMap Predicate (Std.HashMap Object (Array Triple))
  private osp : Std.HashMap Object (Array Triple)

def Store.triples (s : Store) (visible : String → Bool := fun _ => true) : Array Triple :=
  (s.objects visible).flatMap fun
    | .node id => s.nodes[id]!.triples id
    | _ => #[]

def Store.tripleIndex (s : Store) (visible : String → Bool := fun _ => true) : TripleIndex := Id.run do
  let mut spo : Std.HashMap Nat (Array Triple) := {}
  let mut pos : Std.HashMap Predicate (Std.HashMap Object (Array Triple)) := {}
  let mut osp : Std.HashMap Object (Array Triple) := {}
  for t in s.triples visible do
    spo := spo.alter t.subject fun ts => some ((ts.getD #[]).push t)
    pos := pos.alter t.predicate fun objects =>
      some ((objects.getD {}).alter t.object fun ts => some ((ts.getD #[]).push t))
    osp := osp.alter t.object fun ts => some ((ts.getD #[]).push t)
  return ⟨spo, pos, osp⟩

def TripleIndex.find (index : TripleIndex) (subject : Option Nat := none)
    (predicate : Option Predicate := none) (object : Option Object := none) : Array Triple :=
  match subject, predicate, object with
  | some s, p, o => (index.spo.getD s #[]).filter fun t => p.all (· == t.predicate) && o.all (· == t.object)
  | none, some p, some o => (index.pos.getD p {}).getD o #[]
  | none, some p, none => (index.pos.getD p {}).valuesArray.flatten
  | none, none, some o => index.osp.getD o #[]
  | none, none, none => index.spo.valuesArray.flatten

/-! ### Snapshot files -/

private def header := "PUDDING-DB 3"

/-- Save the reachable triples and the scope roots. No types are written. -/
def Store.save (s : Store) (path : System.FilePath) : IO Unit := do
  let tmp := path.addExtension "writing"
  let file ← IO.FS.Handle.mk tmp .writeNew
  try
    file.putStrLn header
    let mut ids : Std.HashMap Nat Nat := {}
    let mut triples := 0
    let mut roots := 0
    for ref in s.objects (fun _ => true) do
      if let .node old := ref then
        -- Children have smaller IDs, so they have already been renumbered.
        let id := ids.size
        for t in s.nodes[old]!.triples id do
          file.putStrLn ("T " ++ (toJson { t with object := renumberObject ids t.object }).compress)
          triples := triples + 1
        ids := ids.insert old id
    for (scope, entries) in s.rootSets do
      for ref in entries.order.valuesArray do
        file.putStrLn ("R " ++ (toJson (scope, renumber ids ref)).compress)
        roots := roots + 1
    file.putStrLn s!"END {triples} {roots}"
    file.flush
    IO.FS.rename tmp path
  catch err =>
    IO.FS.removeFile tmp
    throw err
where
  renumber (ids : Std.HashMap Nat Nat) : Ref → Ref
    | .node id => .node (ids.getD id 0)
    | ref => ref
  renumberObject (ids : Std.HashMap Nat Nat) : Object → Object
    | .ref r => .ref (renumber ids r)
    | head => head

private def decodeRecord [FromJson α] (line : String) : Except String α := do
  fromJson? (← Json.parse (line.drop 2).toString)

/-- Rebuild one node from its head and the rest of its triples. -/
private def Node.ofTriples (head : Object) (rest : Array (Predicate × Ref)) : Except String Node := do
  match head with
  | .seq =>
    unless rest.map Prod.fst == (Array.range rest.size).map Predicate.item do throw "invalid sequence positions"
    return .seq (rest.map Prod.snd)
  | .ctor name =>
    let args ← rest.mapM fun
      | (.arg key, ref) => pure (key, ref)
      | _ => throw "expected a named argument"
    unless strictlyAscending (args.toList.map Prod.fst) do throw "unordered or duplicate arguments"
    return .ctor name args
  | .ref _ => throw "invalid constructor head"

def Store.load (path : System.FilePath) : IO Store := do
  let lines ← IO.FS.lines path
  if lines[0]? == some "PUDDING-DB 1" || lines[0]? == some "PUDDING-DB 2" then
    throw (IO.userError s!"{path} uses an older format, which this version cannot read. Move it aside, then run `pudding import` to rebuild pages from their sources.")
  unless lines[0]? == some header do throw (IO.userError "invalid Pudding DB header or version")
  let mut s := Store.empty
  let mut pending : Option (Object × Array (Predicate × Ref)) := none
  let mut triples := 0
  let mut roots := 0
  for i in [1:lines.size] do
    let line := lines[i]!
    let record : Option Triple ←
      if line.startsWith "T " then some <$> IO.ofExcept (decodeRecord line) else pure none
    -- A new head, or the end of the triples, completes the previous node.
    if record.all (·.predicate == .head) then
      if let some (head, rest) := pending then
        let node ← IO.ofExcept (Node.ofTriples head rest)
        if s.index.contains node then throw (IO.userError "duplicate node")
        s := (s.addNode node).2
        pending := none
    if let some ⟨subject, predicate, object⟩ := record then
      if roots > 0 then throw (IO.userError "triple after roots")
      unless subject == s.nodes.size do throw (IO.userError s!"unexpected subject on line {i+1}")
      triples := triples + 1
      match object with
      | .ref ref =>
        if let .node id := ref then
          unless id < subject do throw (IO.userError "invalid node reference")
        let some (head, rest) := pending | throw (IO.userError "argument before constructor")
        pending := some (head, rest.push (predicate, ref))
      | head => pending := some (head, #[])
    else if line.startsWith "R " then
      let (scope, ref) : String × Ref ← IO.ofExcept (decodeRecord line)
      if let .node id := ref then
        unless id < s.nodes.size do throw (IO.userError "invalid root reference")
      if ((s.rootSets.get? scope).getD {}).position.contains ref then throw (IO.userError "duplicate root")
      s := s.addRoot scope ref
      roots := roots + 1
    else unless i + 1 == lines.size do throw (IO.userError s!"unknown record on line {i+1}")
  unless lines.size > 1 && lines.back? == some s!"END {triples} {roots}" do
    throw (IO.userError "missing or inconsistent Pudding DB trailer")
  return s

end PuddingDB
