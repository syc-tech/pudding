import PuddingCore
import PuddingCore.AuthHTTP

namespace Pudding.Web
open Std Http Async Lean

private def queryArgs (query : URI.Query) : Lean.Json :=
  Lean.Json.mkObj <| query.names.toList.filterMap fun name => do
    let key ← name.decode
    return (key, toJson (← query.get key))

/-- The host owns HTTP, the namespace, the transaction and persistence. -/
def pluginEndpoints (root : System.FilePath) (registry : Plugins.Registry names) : Endpoint := fun parts req => do
  if let some response ← accountEndpoint root parts req then return some response
  let ["api", "plugins", name] := parts.toList | return none
  let some plugin := registry.find? name | return some (← Response.notFound.text "Unknown module.")
  match req.line.method with
  | .get | .head =>
    match plugin.query (queryArgs req.line.uri.query) (← siteContext root) with
    | .ok j => return some (← Response.ok.json j.compress)
    | .error e => return some (← Response.badRequest.text e)
  | .post =>
    unless plugin.canWrite do return some (← Response.forbidden.text "Read-only module.")
    let header := fun (key : Header.Name) => (req.line.headers.get? key).map toString
    unless localHost req &&
        header (.ofString! "x-pudding-action") == some name do
      return some (← Response.forbidden.text "Use the local site to submit this action.")
    let some text ← readTextBody req.body 16384 | return some (← Response.badRequest.text "Invalid submission")
    let .ok args := Lean.Json.parse text | return some (← Response.badRequest.text "Expected JSON.")
    let result ← Auth.reading root fun _ c => do
      let some p ← requestPrincipal root req | return Except.error (Status.unauthorized, "Sign in required")
      let some permission := c.edit? p.user.id | return Except.error (Status.forbidden, "Editor access required")
      let w ← checkout root
      match plugin.apply args (← w.context root) with
      | .error e => return Except.error (Status.badRequest, e)
      | .ok (out, db) =>
        match ← w.publish root db (.editor permission) s!"Plugin action: {name}" with
        | .ok _ => return Except.ok out
        | .error e => return Except.error (Status.conflict, e)
    match result with
    | .ok j => return some (← Response.ok.json j.compress)
    | .error (status, msg) => return some (← (Response.withStatus status).text msg)
  | _ =>
    let allow := if plugin.canWrite then "GET, HEAD, POST" else "GET, HEAD"
    return some (← ((Response.withStatus .methodNotAllowed).header! "Allow" allow).text "Method not allowed")

end Pudding.Web
