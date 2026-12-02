import PuddingCore.Markdown
import PuddingCore.Rank

/-! An outline of rows. Each row is Markdown, and `[[name]]` in a row stands for its child of that name.
Composing a row puts each named child where its name appears. Children that no row text refers to are
listed after it, as in an outliner. Definitions apply to the row that holds them and every row below. -/

namespace Pudding.Outline

/-- One row. The database keeps each row under its own pointer, so edits to different rows merge. -/
structure Row where
  parent : String
  rank : List Nat
  name : Option String
  body : Array Block
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

/-- Siblings are ordered by rank. Two rows added at once can get the same rank, so their ids break ties. -/
def before (a b : String × Row) : Bool :=
  a.2.rank < b.2.rank || (a.2.rank == b.2.rank && a.1 < b.1)

/-- What the rows above have defined. -/
structure Env where
  macros : String := ""
  domain : String := ""
  style : String := ""
  deriving Inhabited, BEq, Repr

def Env.add (env : Env) : Def → Env
  | .macros tex => { env with macros := env.macros ++ tex ++ (if tex.endsWith "\n" then "" else "\n") }
  | .domain s => { env with domain := s }
  | .style s => { env with style := s }

/-- A row's definitions are its top-level `define` blocks, in order. -/
def Env.enter (env : Env) (body : Array Block) : Env :=
  body.foldl (fun env b => match b with | .define d => env.add d | _ => env) env

mutual
/-- The names of the children that a row's text refers to: only those on their own line, or also those
inside a line of text. -/
def blockNames (inline : Bool) : Block → List String
  | .hole n => [n]
  | .paragraph xs | .heading _ xs => inlinesNames inline xs.toList
  | .quote xs => blocksNames inline xs.toList
  | .list _ _ items => itemsNames inline items.toList
  | .table head rows => cellsNames inline head.toList ++ rowsNames inline rows.toList
  | _ => []
def blocksNames (inline : Bool) : List Block → List String
  | [] => []
  | b :: bs => blockNames inline b ++ blocksNames inline bs
def itemsNames (inline : Bool) : List (Item Block) → List String
  | [] => []
  | ⟨_, bs⟩ :: items => blocksNames inline bs.toList ++ itemsNames inline items
def cellsNames (inline : Bool) : List (Array Inline) → List String
  | [] => []
  | c :: cs => inlinesNames inline c.toList ++ cellsNames inline cs
def rowsNames (inline : Bool) : List (Array (Array Inline)) → List String
  | [] => []
  | r :: rs => cellsNames inline r.toList ++ rowsNames inline rs
def inlineNames (inline : Bool) : Inline → List String
  | .hole n => if inline then [n] else []
  | .emphasis xs | .strong xs | .strike xs | .link _ _ xs | .image _ _ xs => inlinesNames inline xs.toList
  | _ => []
def inlinesNames (inline : Bool) : List Inline → List String
  | [] => []
  | x :: xs => inlineNames inline x ++ inlinesNames inline xs
end

/-- Where a child goes: its composed blocks, or `none` if it cannot be placed. -/
abbrev Place := String → Option (Array Block)

/-- A child's blocks can stand in a line of text only if they are all paragraphs. -/
def asInlines (blocks : Array Block) : Option (Array Inline) :=
  blocks.foldlM (init := #[]) fun acc b => match b with
    | .paragraph xs => some (if acc.isEmpty then xs else acc.push .softBreak ++ xs)
    | _ => none

mutual
def fillInline (env : Env) (place : Place) : Inline → Array Inline
  | .hole n => ((place n).bind asInlines).getD #[.hole n]
  | .math d m tex => #[.math d (if m.isEmpty then env.macros else m) tex]
  | .emphasis xs => #[.emphasis (fillInlines env place xs.toList)]
  | .strong xs => #[.strong (fillInlines env place xs.toList)]
  | .strike xs => #[.strike (fillInlines env place xs.toList)]
  | .link u t xs => #[.link u t (fillInlines env place xs.toList)]
  | .image u t xs => #[.image u t (fillInlines env place xs.toList)]
  | x => #[x]
def fillInlines (env : Env) (place : Place) : List Inline → Array Inline
  | [] => #[]
  | x :: xs => fillInline env place x ++ fillInlines env place xs
def fillCells (env : Env) (place : Place) : List (Array Inline) → Array (Array Inline)
  | [] => #[]
  | c :: cs => #[fillInlines env place c.toList] ++ fillCells env place cs
def fillRows (env : Env) (place : Place) : List (Array (Array Inline)) → Array (Array (Array Inline))
  | [] => #[]
  | r :: rs => #[fillCells env place r.toList] ++ fillRows env place rs
def fillBlock (env : Env) (place : Place) : Block → Array Block
  | .hole n => (place n).getD #[.hole n]
  | .define _ => #[]
  | .diagram d s sub v =>
    #[.diagram (if d.isEmpty then env.domain else d) (if s.isEmpty then env.style else s) sub v]
  | .paragraph xs => #[.paragraph (fillInlines env place xs.toList)]
  | .heading l xs => #[.heading l (fillInlines env place xs.toList)]
  | .quote xs => #[.quote (fillBlocks env place xs.toList)]
  | .list s t items => #[.list s t (fillItems env place items.toList)]
  | .table head rows => #[.table (fillCells env place head.toList) (fillRows env place rows.toList)]
  | b => #[b]
def fillBlocks (env : Env) (place : Place) : List Block → Array Block
  | [] => #[]
  | b :: bs => fillBlock env place b ++ fillBlocks env place bs
def fillItems (env : Env) (place : Place) : List (Item Block) → Array (Item Block)
  | [] => #[]
  | ⟨c, bs⟩ :: items => #[⟨c, fillBlocks env place bs.toList⟩] ++ fillItems env place items
end

/-- The children of a row, in order. -/
abbrev Children := String → Array (String × Row)

/-- Compose a row with everything below it. `fuel` bounds the depth, and `path` holds the rows above,
so a cycle stops instead of repeating. -/
def compose (children : Children) : Nat → Env → List String → String → Row → Array Block
  | 0, _, _, _, row => row.body
  | fuel + 1, env, path, id, row =>
    let env := env.enter row.body
    let kids := (children id).filter fun (k, _) => !(id :: path).contains k
    let composed := kids.map fun (k, r) => (k, r, compose children fuel env (id :: path) k r)
    let named := fun n => composed.find? fun (_, r, _) => r.name == some n
    let place : Place := fun n => (named n).map (·.2.2)
    let onOwnLine := blocksNames false row.body.toList
    let inText := blocksNames true row.body.toList
    -- A child is placed if the text names it, no earlier sibling has the same name, and it fits where it
    -- is named. A child of more than paragraphs does not fit in a line of text, so it is also listed.
    let placed := fun (k : String) (r : Row) (blocks : Array Block) => match r.name with
      | some n => ((named n).map (·.1)) == some k &&
        (onOwnLine.contains n || (inText.contains n && (asInlines blocks).isSome))
      | none => false
    -- Empty rows are left out, so they do not show as empty bullets.
    let listed := (composed.filter fun (k, r, b) => !placed k r b && !b.isEmpty).map fun (_, _, b) => (⟨none, b⟩ : Item Block)
    fillBlocks env place row.body.toList ++ (if listed.isEmpty then #[] else #[.list none true listed])

/-- The rows of one outline, keyed by id. -/
structure Rows where
  rows : Std.TreeMap String Row := {}

def Rows.children (o : Rows) : Children :=
  let groups : Std.HashMap String (Array (String × Row)) :=
    o.rows.foldl (fun m id r => m.alter r.parent fun xs => some ((xs.getD #[]).push (id, r))) {}
  fun id => (groups.getD id #[]).qsort before

/-- Compose a row and everything below it into blocks. -/
def Rows.compose (o : Rows) (id : String) : Array Block :=
  match o.rows.get? id with
  | none => #[]
  | some row => let children := o.children; Outline.compose children (o.rows.size + 1) {} [] id row

end Pudding.Outline
