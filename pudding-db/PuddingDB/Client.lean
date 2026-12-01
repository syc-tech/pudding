import PuddingDB.Socket
import PuddingDB.Datalog

namespace PuddingDB
open Lean

/-- Lean turns each bound type into a structural pattern at the call site. -/
structure Connection extends Socket.Client where
  aliases : Query.Aliases := []

def Connection.bindType (c : Connection) (aliasName : String) (α : Type)
    (pattern : HasSchema α := by pudding_schema) : Connection :=
  { c with aliases := (aliasName, pattern.schema) :: c.aliases }

private def queryRequest (c : Connection) (language : String) (spec params : Json)
    (mode : Query.Mode) (commit : Option String) : IO Json := do
  let response ← c.request [("op", "query"), ("language", toJson language), ("spec", spec),
    ("params", params), ("aliases", toJson c.aliases), ("mode", toJson mode), ("commit", toJson commit)]
  if let .ok e := response.getObjValAs? String "error" then
    throw (IO.userError s!"Database query failed: {e} {(response.getObjVal? "detail").toOption.getD Json.null}")
  return response

/-- Match every visible object against a type's structure, then decode the results in the application. -/
def Connection.find (c : Connection) (α : Type) [Decode α] (commit : Option String := none)
    (pattern : HasSchema α := by pudding_schema) : IO (Array α) := do
  let response ← queryRequest c "type" (toJson pattern.schema) Json.null .execute commit
  let values : Array Value ← IO.ofExcept (response.getObjValAs? (Array Value) "rows")
  IO.ofExcept (pattern.schema.decodeMatches values)

def Connection.query (c : Connection) (sql : String) (params : Json := Json.mkObj [])
    (mode := Query.Mode.execute) (commit : Option String := none) : IO Json :=
  queryRequest c "sql" (toJson sql) params mode commit

def Connection.datalog (c : Connection) (program : Datalog.Program)
    (mode := Query.Mode.execute) (commit : Option String := none) : IO Json :=
  queryRequest c "datalog" (toJson program) Json.null mode commit

end PuddingDB
