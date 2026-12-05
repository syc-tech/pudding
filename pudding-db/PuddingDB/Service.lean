import PuddingDB.Client
import PuddingDB.Translate
import PuddingCore.Auth

namespace PuddingDB.Service
open Lean History
private def err (code : String) (detail : Lean.Json := .null) :=
  Lean.Json.mkObj [("error", toJson code), ("detail", detail)]

/-- Anyone can register, so accounts other than administrators get a budget for recursive queries. -/
private def datalogLimit (role : Pudding.Auth.Role) : Option Nat :=
  if role == .admin then none else some 5000000

private def query (role : Pudding.Auth.Role) (args : Lean.Json) (view : View) : IO (Except String Lean.Json) := do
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
      | .ok schema => return .ok (Lean.Json.mkObj [("rows", toJson (view.select schema))])
      | .error e => return .error e
    | "sql" =>
      let plan := spec.getStr? >>= fun sql => Query.plan sql ((args.getObjVal? "params").toOption.getD .null) aliases
      match plan with
      | .ok p => Query.run p view mode
      | .error e => return .error e
    | "datalog" =>
      match fromJson? spec with
      | .ok p => Datalog.run p aliases view mode (datalogLimit role)
      | .error e => return .error e
    | _ => return .error "Unknown query language"

/-- Commit a transaction with permission to change every place it lands in. -/
private def commitWith {σ : Type} {c : Pudding.Auth.Current σ} (root : System.FilePath) (tx : Transaction)
    (permission : Pudding.Auth.CommitTo c (Pudding.Auth.placesOf tx)) : IO (Except Rejection String) :=
  publish root permission.user tx

/-- Answer one request. Its token's authority is what the account may do now, narrowed by the token's
grant if it is one; `grant` makes a narrower token, and `revoke` ends the one it is sent with. -/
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
  let some actor ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
  unless Pudding.Auth.Limits.allows actor.limits.ops op do return err "forbidden"
  -- The socket is the administrators'. Others use it only when they have opened it to them; every read and
  -- commit checks this again, as the accounts are when it is made.
  unless ← Pudding.Auth.reading root fun _ c => pure (c.mayConnect actor.user.id) do return err "forbidden"
  if op == "grant" then
    let limit := fun (k : String) => (args.getObjValAs? (Array String) k).toOption
    let seconds := (args.getObjValAs? Nat "seconds").toOption.getD 3600
    match ← Pudding.Auth.grant root actor ⟨limit "read", limit "write", limit "ops"⟩ seconds with
    | some grant => return Lean.Json.mkObj [("token", toJson grant)]
    | none => return err "unauthorized"
  if op == "revoke" then
    Pudding.Auth.logout root actor
    return Lean.Json.mkObj [("revoked", true)]
  -- `CommitTo` decides for each place a change lands in, by the same rule as the site.
  if op == "put" then
    -- Write a translated object back where it was read from.
    let .ok base := args.getObjValAs? String "base" | return err "invalid_request"
    let .ok origin := args.getObjValAs? Translate.Origin "origin" | return err "invalid_request"
    let .ok value := args.getObjValAs? Value "value" | return err "invalid_request"
    return ← Pudding.Auth.reading root fun _ c => do
      let some current ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
      let some permission := c.commitTo? current.user.id current.limits [⟨origin.scope, some origin.name⟩]
        | return err "forbidden"
      match ← Translate.put root permission.user base origin value with
      | .ok id => return Lean.Json.mkObj [("id", toJson id)]
      | .error e => return err "rejected" (toJson e)
  if op == "commit" then
    let .ok tx := args.getObjValAs? Transaction "transaction" | return err "invalid_transaction"
    -- Account changes wait until the commit is made, so the permission holds when it is.
    return ← Pudding.Auth.reading root fun _ c => do
      let some current ← Pudding.Auth.authenticate root token (database := true) | return err "unauthorized"
      let some permission := c.commitTo? current.user.id current.limits (Pudding.Auth.placesOf tx) | return err "forbidden"
      match ← commitWith root tx permission with
      | .ok id => return Lean.Json.mkObj [("id", toJson id)]
      | .error .unknownBase => return err "unknown_base"
      | .error (.invalid msg) => return err "invalid_transaction" (toJson msg)
      | .error (.conflict h keys) =>
        return err "conflict" (Lean.Json.mkObj [("head", toJson h), ("scopes", toJson keys)])
  unless ["read","public","query","pointer","pointers"].contains op do return err "unknown_operation"
  -- A checkout carries the commit's author and message, which can name what others are writing.
  if op == "read" && actor.user.role != .admin then return err "forbidden"
  let head ← Version.current root
  let commit? : Except String (Option String) := match args.getObjVal? "commit" with
    | .error _ => .ok none
    | .ok v => fromJson? v
  let .ok requested := commit? | return err "invalid_commit"
  let id := requested.getD head.id
  let some version ← head.find? id | return err "unknown_commit"
  -- Access depends on scopes, so the service needs no application types. A read is allowed by the
  -- accounts as they are when it starts.
  let visible ← Pudding.Auth.reading root fun _ c => pure (c.visible actor.user.id actor.limits)
  if op == "pointer" then
    let .ok scope := args.getObjValAs? String "scope" | return err "invalid_request"
    let .ok name := args.getObjValAs? String "name" | return err "invalid_request"
    unless visible scope do return err "forbidden"
    return Lean.Json.mkObj [("id", toJson id), ("target", toJson (← version.pointer? scope name))]
  if op == "pointers" then
    let .ok scope := args.getObjValAs? String "scope" | return err "invalid_request"
    let pre := (args.getObjValAs? String "prefix").toOption.getD ""
    unless visible scope do return err "forbidden"
    return Lean.Json.mkObj [("id", toJson id), ("pointers", toJson ((← version.pointersUnder scope pre).map fun (name, target) => ({ name, target } : Named)))]
  if op == "read" then
    let parents ← version.parents
    let view : Socket.Checkout := ⟨id, parents.map (·.1), parents.map (·.2),
      (version.commit.map (·.author)).getD "", (version.commit.map (·.message)).getD "",
      diff .empty (← version.state visible)⟩
    return Lean.Json.mkObj [("commit", toJson view)]
  if op == "query" then
    let rules ← Translate.rules version
    let view := Translate.translated (← version.view visible) (rules.map (·.2))
    match ← query actor.user.role args view with
    | .ok result =>
      let result := result.setObjVal! "commit" (toJson id)
      -- On request, say where each translated object of this type was read from, so it can be written.
      if (args.getObjValAs? Bool "origins").toOption == some true then
        if let .ok schema := (args.getObjVal? "spec" >>= fromJson? : Except String Schema) then
          let found ← Translate.origins version visible rules schema
          return result.setObjVal! "origins" (toJson (found.map fun (v, o) =>
            Lean.Json.mkObj [("value", toJson v), ("origin", toJson o)]))
      return result
    | .error e => return err "invalid_query" (toJson e)
  -- Public values are the scope's members and what its pointers refer to, such as the site's pages.
  unless visible publicScope do return err "forbidden"
  let all ← version.state (· == publicScope)
  let targets := (← version.pointersUnder publicScope "").map (·.2.value)
  return Lean.Json.mkObj [("id", toJson id), ("values", toJson (all.roots publicScope ++ targets))]

end PuddingDB.Service
