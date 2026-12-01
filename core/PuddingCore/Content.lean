import Lean
import PuddingDB.Instances

namespace Pudding

inductive Inline where
  | text (value : String)
  | entity (value : String)
  | softBreak | hardBreak
  | code (value : String)
  | emphasis (children : Array Inline)
  | strong (children : Array Inline)
  | strike (children : Array Inline)
  | link (url title : String) (children : Array Inline)
  | image (url title : String) (alt : Array Inline)
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

structure Item (α : Type) where
  checked : Option Bool
  blocks : Array α
  deriving Inhabited, BEq, Lean.ToJson, Lean.FromJson, PuddingDB.Encode, PuddingDB.Decode

inductive Block where
  | paragraph (body : Array Inline)
  | heading (level : Nat) (body : Array Inline)
  | code (info value : String)
  | rule
  | quote (blocks : Array Block)
  | list (start : Option Nat) (tight : Bool) (items : Array (Item Block))
  | table (header : Array (Array Inline)) (rows : Array (Array (Array Inline)))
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
  | .text s | .entity s | .code s => s
  | .hardBreak | .softBreak => " "
  | .strong xs | .emphasis xs | .strike xs | .link _ _ xs | .image _ _ xs =>
    String.join (xs.toList.map Inline.plain)

/-- Opt a Lean type into public HTML rendering. -/
class ToHtml (α : Type) where
  toHtml : α → String
export ToHtml (toHtml)

end Pudding
