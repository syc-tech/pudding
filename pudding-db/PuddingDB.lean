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

/-- `(subject, "@", constructor)` gives a node's head. Every argument has its own triple. -/
structure Triple where
  subject : Nat
  predicate : String
  object : Ref
  deriving BEq, Hashable, Inhabited, Repr

/-- Lean's tuple codec nests pairs, so write the three positions as one flat array. -/
instance : ToJson Triple := ⟨fun t => .arr #[toJson t.subject, toJson t.predicate, toJson t.object]⟩

instance : FromJson Triple where
  fromJson?
    | .arr #[s, p, o] => return ⟨← fromJson? s, ← fromJson? p, ← fromJson? o⟩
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
  | .seq items => #[⟨id, headPredicate, .str seqHead⟩] ++ items.mapIdx fun i r => ⟨id, toString i, r⟩
  | .ctor name args => #[⟨id, headPredicate, .str name⟩] ++ args.map fun (k, r) => ⟨id, k, r⟩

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
    let mut refs : Std.TreeMap String Ref := {}
    for (key, arg) in args do
      let (ref, next) := s.intern arg
      s := next
      refs := refs.insert key ref
    return s.addNode (.ctor name refs.toArray)

/-- Find an existing structure without adding nodes. -/
private partial def Store.find? (s : Store) : Value → Option Ref
  | .str x => some (.str x)
  | .int n => some (.int n)
  | .seq items => do return .node (← s.index[Node.seq (← items.mapM s.find?)]?)
  | .ctor name args => do
    let mut refs : Std.TreeMap String Ref := {}
    for (key, arg) in args do refs := refs.insert key (← s.find? arg)
    return .node (← s.index[Node.ctor name refs.toArray]?)

private def Store.addRoot (s : Store) (scope : String) (ref : Ref) : Store :=
  { s with rootSets := s.rootSets.alter scope fun roots => some ((roots.getD {}).add ref) }

def Store.insertValue (s : Store) (scope : String) (value : Value) : Store :=
  let (ref, s) := s.intern value
  s.addRoot scope ref

/-- Remove a root. Structures shared with other roots remain available through them. -/
def Store.eraseValue (s : Store) (scope : String) (value : Value) : Store :=
  match s.find? value with
  | none => s
  | some ref => { s with rootSets := s.rootSets.alter scope fun roots => do
      let next := (← roots).remove ref
      if next.order.isEmpty then none else some next }

def Store.insert {α : Type} [Encode α] (s : Store) (value : α) (scope := "main") : Store :=
  s.insertValue scope (encode value)

def Store.contains (s : Store) (scope : String) (value : Value) : Bool :=
  match s.rootSets.get? scope, s.find? value with
  | some roots, some ref => roots.position.contains ref
  | _, _ => false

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

/-- Match an object's whole structure. Shared nodes are checked once per shape. -/
private partial def Store.fits (s : Store) (schema : Schema) (shape : Nat) (ref : Ref) :
    StateM (Std.HashMap (Nat × Nat) Bool) Bool := do
  let some expected := schema.shapes[shape]? | return false
  match expected, ref with
  | .any, _ | .str, .str _ | .int, .int _ | .nat, .int (.ofNat _) => return true
  | .seq _, .node id | .sum _, .node id =>
    if let some known := (← get)[(shape, id)]? then return known
    let result ← match expected, s.nodes[id]! with
      | .seq item, .seq items => items.allM (s.fits schema item)
      | .sum ctors, .ctor name args =>
        match ctors.find? (·.1 == name) with
        | none => pure false
        | some (_, fields) =>
          if fields.map Prod.fst != args.map Prod.fst then pure false
          else (fields.zip args).allM fun (field, arg) => s.fits schema field.2 arg.2
      | _, _ => pure false
    modify (·.insert (shape, id) result)
    return result
  | _, _ => return false

/-- Match every visible object against a structural pattern. -/
def Store.select (s : Store) (schema : Schema) (visible : String → Bool := fun _ => true) : Array Value :=
  let refs := ((s.objects visible).filterM (s.fits schema 0)).run' {}
  refs.run.map s.resolve

/-- Turn an application type into a pattern, match every object in a scope, and decode the results. -/
def Store.query (s : Store) (α : Type) [Decode α] (scope := "main")
    (pattern : HasSchema α := by pudding_schema) : Except String (Array α) :=
  (s.select pattern.schema (· == scope)).mapM decode

/-! ### Triples -/

/-- Three orderings cover all eight combinations of bound positions. Build an index for repeated
lookups. It is derived from the triples and is never saved. -/
structure TripleIndex where
  private mk ::
  private spo : Std.HashMap Nat (Array Triple)
  private pos : Std.HashMap String (Std.HashMap Ref (Array Triple))
  private osp : Std.HashMap Ref (Array Triple)

def Store.triples (s : Store) (visible : String → Bool := fun _ => true) : Array Triple :=
  (s.objects visible).flatMap fun
    | .node id => s.nodes[id]!.triples id
    | _ => #[]

def Store.tripleIndex (s : Store) (visible : String → Bool := fun _ => true) : TripleIndex := Id.run do
  let mut spo : Std.HashMap Nat (Array Triple) := {}
  let mut pos : Std.HashMap String (Std.HashMap Ref (Array Triple)) := {}
  let mut osp : Std.HashMap Ref (Array Triple) := {}
  for t in s.triples visible do
    spo := spo.alter t.subject fun ts => some ((ts.getD #[]).push t)
    pos := pos.alter t.predicate fun objects =>
      some ((objects.getD {}).alter t.object fun ts => some ((ts.getD #[]).push t))
    -- Constructor names share this map with strings. The predicate tells them apart.
    osp := osp.alter t.object fun ts => some ((ts.getD #[]).push t)
  return ⟨spo, pos, osp⟩

def TripleIndex.find (index : TripleIndex) (subject : Option Nat := none)
    (predicate : Option String := none) (object : Option Ref := none) : Array Triple :=
  match subject, predicate, object with
  | some s, p, o => (index.spo.getD s #[]).filter fun t => p.all (· == t.predicate) && o.all (· == t.object)
  | none, some p, some o => (index.pos.getD p {}).getD o #[]
  | none, some p, none => (index.pos.getD p {}).valuesArray.flatten
  | none, none, some o => index.osp.getD o #[]
  | none, none, none => index.spo.valuesArray.flatten

/-! ### Snapshot files -/

private def header := "PUDDING-DB 2"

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
          file.putStrLn ("T " ++ (toJson { t with object := renumber ids t.object }).compress)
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

private def decodeRecord [FromJson α] (line : String) : Except String α := do
  fromJson? (← Json.parse (line.drop 2).toString)

/-- Rebuild one node from all the triples that share its subject. -/
private def Node.ofTriples (head : String) (args : Array (String × Ref)) : Except String Node := do
  if head == seqHead then
    unless args.map Prod.fst == (Array.range args.size).map toString do throw "invalid sequence positions"
    return .seq (args.map Prod.snd)
  if head.isEmpty then throw "missing constructor name"
  for (a, b) in args.zip (args.extract 1 args.size) do
    unless a.1 < b.1 do throw "unordered or duplicate arguments"
  return .ctor head args

def Store.load (path : System.FilePath) : IO Store := do
  let lines ← IO.FS.lines path
  if lines[0]? == some "PUDDING-DB 1" then
    throw (IO.userError s!"{path} uses the older typed format, which this version cannot read. Move it aside, then run `pudding import` to rebuild pages from their sources.")
  unless lines[0]? == some header do throw (IO.userError "invalid Pudding DB header or version")
  let mut s := Store.empty
  let mut pending : Option (String × Array (String × Ref)) := none
  let mut triples := 0
  let mut roots := 0
  for i in [1:lines.size] do
    let line := lines[i]!
    let record : Option Triple ←
      if line.startsWith "T " then some <$> IO.ofExcept (decodeRecord line) else pure none
    -- A new head, or the end of the triples, completes the previous node.
    if record.all (·.predicate == headPredicate) then
      if let some (head, args) := pending then
        let node ← IO.ofExcept (Node.ofTriples head args)
        if s.index.contains node then throw (IO.userError "duplicate node")
        s := (s.addNode node).2
        pending := none
    if let some ⟨subject, predicate, object⟩ := record then
      if roots > 0 then throw (IO.userError "triple after roots")
      unless subject == s.nodes.size do throw (IO.userError s!"unexpected subject on line {i+1}")
      if let .node id := object then
        unless id < subject do throw (IO.userError "invalid node reference")
      triples := triples + 1
      if predicate == headPredicate then
        let .str head := object | throw (IO.userError "invalid constructor")
        pending := some (head, #[])
      else
        let some (head, args) := pending | throw (IO.userError "argument before constructor")
        pending := some (head, args.push (predicate, object))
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
