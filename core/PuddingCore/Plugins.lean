import PuddingDB
import PuddingCore.Response

namespace Pudding.Plugins
open Lean PuddingDB

inductive Capability where
  | readOwn | writeOwn | readPublicPages
  deriving DecidableEq

/-- The host supplies only the operations covered by grants. No store or file handle is exposed. -/
structure Context (grants : List Capability) where
  private mk ::
  private own : Capability.readOwn ∈ grants → (α : Type) → [Decode α] → HasSchema α → Except String (Array α)
  private pages : Capability.readPublicPages ∈ grants → Except String (Array API.PageResponse)

def Context.query (ctx : Context grants) (α : Type) [Decode α]
    (pattern : HasSchema α := by pudding_schema) (h : Capability.readOwn ∈ grants := by decide) :=
  ctx.own h α pattern

def Context.publicPages (ctx : Context grants) (h : Capability.readPublicPages ∈ grants := by decide) :=
  ctx.pages h

/-- An additive contribution to this module's namespace. Only the host chooses the target scope. -/
structure Addition where
  private mk ::
  private value : Value

def addObject {α : Type} [Encode α] [Decode α] (value : α)
    (pattern : HasSchema α := by pudding_schema) : Except String Addition := do
  return ⟨← toValue value pattern⟩

structure WriteAction (grants : List Capability) where
  permitted : Capability.writeOwn ∈ grants := by decide
  run : Context grants → Json → Except String (Json × Array Addition)

structure Module (grants : List Capability) where
  objects : Except String Store := .ok Store.empty
  query : Context grants → Json → Except String Json
  action : Option (WriteAction grants) := none

/-- Mount names cannot contain a colon, so plugin scopes cannot clash with each other or the host's. -/
private def pluginScope (name : String) : String := "plugin:" ++ name

private def context (name : String) (objects : Except String Store) (db : Store) : Context grants where
  own _ α _ pattern := do
    let declared := (← objects).select pattern.schema
    let saved := db.select pattern.schema (· == pluginScope name)
    let mut seen : Std.HashSet Value := {}
    let mut values := #[]
    for v in declared ++ saved do
      unless seen.contains v do
        values := values.push v
        seen := seen.insert v
    pattern.schema.decodeMatches values
  pages _ := do return (← db.query Page publicScope).map API.PageResponse.ofPage

structure Installed where
  private mk ::
  private queryImpl : Store → Json → Except String Json
  private actionImpl : Option (Store → Json → Except String (Json × Store))

def Installed.query (plugin : Installed) (args : Json) (db := Store.empty) :=
  plugin.queryImpl db args

def Installed.canWrite (plugin : Installed) := plugin.actionImpl.isSome

def Installed.apply (plugin : Installed) (args : Json) (db := Store.empty) : Except String (Json × Store) := do
  let some action := plugin.actionImpl | throw "This module has no write action."
  action db args

private def validName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-')

inductive Registry : List String → Type where
  | empty : Registry []
  | private mount (name : String) (plugin : Installed) (tail : Registry names)
      (fresh : name ∉ names) (valid : validName name = true) : Registry (name :: names)

/-- The host names the mount and grants capabilities explicitly at registration. -/
def Registry.register (r : Registry names) (name : String) (grants : List Capability)
    (m : Module grants) (fresh : name ∉ names := by decide)
    (valid : validName name = true := by native_decide) : Registry (name :: names) :=
  let query db := m.query (context name m.objects db)
  let action := m.action.map fun a db args => do
    let (out, additions) ← a.run (context name m.objects db) args
    let db ← additions.foldlM (fun s entry =>
      s.insertValue (pluginScope name) entry.value) db
    return (out, db)
  .mount name ⟨query, action⟩ r fresh valid

def Registry.find? (r : Registry names) (name : String) : Option Installed :=
  match r with
  | .empty => none
  | .mount key plugin tail _ _ => if name == key then some plugin else tail.find? name

end Pudding.Plugins
