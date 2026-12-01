import PuddingDB.Client
import PuddingCore.Auth

namespace PuddingDB.Service
open Lean History
private def err (code : String) (detail : Lean.Json := .null) :=
  Lean.Json.mkObj [("error", toJson code), ("detail", detail)]

/-- Anyone can register, so accounts other than administrators get a budget for recursive queries. -/
private def datalogLimit (role : Pudding.Auth.Role) : Option Nat :=
  if role == .admin then none else some 5000000

private def query (role : Pudding.Auth.Role) (args : Lean.Json) (source : Query.Source) : IO (Except String Lean.Json) := do
  let input : Except String (String × Lean.Json × Query.Mode × Query.Aliases) := do
    let mode ← match args.getObjVal? "mode" with
      | .ok value => fromJson? value
      | .error _ => pure .execute
    let aliases ← match args.getObjVal? "aliases" with
      | .ok value => fromJson? value
      | .error _ => pure []
    return (← args.getObjValAs? String "language", ← args.getObjVal? "spec", mode, aliases)
  match input with
  | .error e => return .error e
  | .ok (language, spec, mode, aliases) =>
    match language with
    | "type" =>
      match (fromJson? spec : Except String Schema) with
      | .ok schema => return .ok (Lean.Json.mkObj [("rows", toJson (source schema))])
      | .error e => return .error e
    | "sql" =>
      let plan := spec.getStr? >>= fun sql => Query.plan sql ((args.getObjVal? "params").toOption.getD .null) aliases
      match plan with
      | .ok p => Query.run p source mode
      | .error e => return .error e
    | "datalog" =>
      match fromJson? spec with
      | .ok p => Datalog.run p aliases source mode (datalogLimit role)
      | .error e => return .error e
    | _ => return .error "Unknown query language"

def handle (root : System.FilePath) (args : Lean.Json) : IO Lean.Json := do
  let .ok op := args.getObjValAs? String "op" | return err "invalid_request"
  if op == "login" then
    let .ok name := args.getObjValAs? String "login" | return err "invalid_request"
    let .ok password := args.getObjValAs? String "password" | return err "invalid_request"
    match ← Pudding.Auth.login root name password with
    | .success _ token => return Lean.Json.mkObj [("token", toJson token)]
    | .denied => return err "unauthorized"
    | .throttled => return err "throttled"
  let .ok token := args.getObjValAs? String "token" | return err "unauthorized"
  let some actor ← Pudding.Auth.authenticate root token | return err "unauthorized"
  if op == "commit" then
    unless actor.user.role == .admin do return err "forbidden"
    let .ok tx := args.getObjValAs? Transaction "transaction" | return err "invalid_transaction"
    -- Account changes and the authorization-to-commit decision are serialized.
    return ← Pudding.withAccountLock root false do
      let some current ← Pudding.Auth.authenticate root token | return err "unauthorized"
      unless current.user.role == .admin do return err "forbidden"
      match ← publish root current.user.id tx with
      | .ok id => return Lean.Json.mkObj [("id", toJson id)]
      | .error .unknownBase => return err "unknown_base"
      | .error (.invalid msg) => return err "invalid_transaction" (toJson msg)
      | .error (.conflict h keys) =>
        return err "conflict" (Lean.Json.mkObj [("head", toJson h), ("scopes", toJson keys)])
  unless ["read","public","query","pointer"].contains op do return err "unknown_operation"
  if op == "read" && actor.user.role != .admin then return err "forbidden"
  let head ← Version.current root
  let commit? : Except String (Option String) := match args.getObjVal? "commit" with
    | .error _ => .ok none
    | .ok v => fromJson? v
  let .ok requested := commit? | return err "invalid_commit"
  let id := requested.getD head.id
  let some version ← head.find? id | return err "unknown_commit"
  -- Access depends on scopes, so the service needs no application types.
  let visible := fun scope => actor.user.role == .admin || scope == publicScope
  if op == "pointer" then
    let .ok scope := args.getObjValAs? String "scope" | return err "invalid_request"
    let .ok name := args.getObjValAs? String "name" | return err "invalid_request"
    unless visible scope do return err "forbidden"
    return Lean.Json.mkObj [("id", toJson id), ("target", toJson (← version.pointer? scope name))]
  if op == "read" then
    let parents ← version.parents
    let view : Socket.Checkout := ⟨id, parents.map (·.1), parents.map (·.2),
      (version.commit.map (·.author)).getD "", (version.commit.map (·.message)).getD "",
      diff .empty (← version.state)⟩
    return Lean.Json.mkObj [("commit", toJson view)]
  if op == "query" then
    let all ← version.state visible
    match ← query actor.user.role args (all.select ·) with
    | .ok result => return result.setObjVal! "commit" (toJson id)
    | .error e => return err "invalid_query" (toJson e)
  let all ← version.state (· == publicScope)
  return Lean.Json.mkObj [("id", toJson id), ("values", toJson (all.roots publicScope))]

end PuddingDB.Service
