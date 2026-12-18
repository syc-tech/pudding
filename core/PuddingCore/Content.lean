import Lean
import PuddingDB.Instances

namespace Pudding

inductive Inline where
  | text (value : String)
  | entity (value : String)
  /-- A literal tag. Renderers must check it even when it came from a stored value. -/
  | htmlTag (tag : String)
  | softBreak | hardBreak
  | code (value : String)
  | emphasis (children : Array Inline)
  | strong (children : Array Inline)
  | strike (children : Array Inline)
  | link (url title : String) (children : Array Inline)
  | image (url title : String) (alt : Array Inline)
  /-- LaTeX. `macros` holds the definitions in force here; it is empty until the outline fills it. -/
  | math (display : Bool) (macros tex : String)
  /-- Written `[[name]]`. Composing an outline puts the child row with this name here. -/
  | hole (name : String)
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

structure Item (α : Type) where
  checked : Option Bool
  blocks : Array α
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

/-- Definitions that apply to the row that contains them and to every row below it. -/
inductive Def where
  | macros (tex : String)
  | domain (penrose : String)
  | style (penrose : String)
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

inductive Block where
  | paragraph (body : Array Inline)
  | heading (level : Nat) (body : Array Inline)
  | code (info value : String)
  | rule
  | quote (blocks : Array Block)
  | list (start : Option Nat) (tight : Bool) (items : Array (Item Block))
  | table (header : Array (Array Inline)) (rows : Array (Array (Array Inline)))
  /-- A Penrose diagram. Domain and style are empty until the outline fills them from its definitions. -/
  | diagram (domain style substance variation : String)
  | define (definition : Def)
  /-- A paragraph that holds only `[[name]]`. Composing an outline puts the child's blocks here. -/
  | hole (name : String)
  /-- Markdown that the parser keeps exactly as written, because it does not understand it. -/
  | raw (source : String)
  /-- A named table of data, written as CSV in a ```` ```dataset name=NAME ```` block. Charts use it by name. -/
  | dataset (name : String) (columns : Array String) (rows : Array (Array String))
  /-- A chart of a dataset in the same notebook: `bar`, `line` or `scatter`, from column `x` to column `y`. -/
  | chart (kind dataset x y title : String)
  /-- Markdown from another site, such as a post on GitHub, written as a URL in an ```` ```include ```` block.
  The notebook keeps a copy, fetched by the server, and composing puts that copy here. -/
  | include (url : String)
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

structure Page where
  /-- Site-relative HTML route, e.g. "guides/start.html". -/
  path : String
  title : String
  blocks : Array Block
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

def checkedRoute (route : String) : Except String System.FilePath := do
  let parts := route.splitOn "/"
  if !route.endsWith ".html" || route.contains '\\' || route.contains ':' || route.toList.any (fun c => c.toNat < 32) ||
      parts.any (fun part => part.isEmpty || part.startsWith ".") then
    throw s!"invalid page path {route}"
  return System.FilePath.mk route

def Page.checkedPath (page : Page) := checkedRoute page.path

partial def Inline.plain : Inline → String
  | .text s | .entity s | .code s | .math _ _ s => s
  | .htmlTag _ => ""
  | .hole name => "[[" ++ name ++ "]]"
  | .hardBreak | .softBreak => " "
  | .strong xs | .emphasis xs | .strike xs | .link _ _ xs | .image _ _ xs =>
    String.join (xs.toList.map Inline.plain)

/-- Opt a Lean type into public HTML rendering. -/
class ToHtml (α : Type) where
  toHtml : α → String
export ToHtml (toHtml)

end Pudding
