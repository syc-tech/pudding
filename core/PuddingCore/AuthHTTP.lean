import PuddingCore.Auth
import PuddingCore.Server

namespace Pudding.Web
open Std Http Async Lean

def header? (req : Request Body.Stream) (name : Header.Name) :=
  (req.line.headers.get? name).map toString

def localHost (req : Request Body.Stream) : Bool :=
  let host := (header? req (.ofString! "Host")).getD ""
  match host.splitOn ":" with
  | [h] => h == "localhost" || h == "127.0.0.1"
  | [h, port] => (h == "localhost" || h == "127.0.0.1") && !port.isEmpty && port.toList.all Char.isDigit
  | _ => false

/-- The public address, such as `https://notes.example.com`, when the site is served to other machines
through an HTTPS proxy. Requests from it are trusted like requests from this machine. -/
def publicOrigin : IO (Option String) := IO.getEnv "PUDDING_ORIGIN"

/-- A comma-separated list from the environment. -/
def envList (name : String) : IO (List String) := do
  return ((← IO.getEnv name).getD "").splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)

def trustedHost (req : Request Body.Stream) : IO Bool := do
  if localHost req then return true
  -- Host names this server answers to, such as `notes.example.com` or `192.168.1.20:8080`.
  if (← envList "PUDDING_HOSTS").contains ((header? req (.ofString! "Host")).getD "") then return true
  let some origin ← publicOrigin | return false
  let host := (header? req (.ofString! "Host")).getD ""
  return !host.isEmpty && (origin == "https://" ++ host || origin == "http://" ++ host)

private def sameOrigin (req : Request Body.Stream) : IO Bool := do
  let host := (header? req (.ofString! "host")).getD ""
  let origin := (header? req (.ofString! "origin")).getD ""
  return (← trustedHost req) && (origin == "http://" ++ host || origin == "https://" ++ host)

private def requestToken (req : Request Body.Stream) : Option String := do
  if let some auth := header? req (.ofString! "authorization") then
    guard (auth.startsWith "Bearer ")
    return (auth.drop 7).toString
  let cookies := ((header? req (.ofString! "cookie")).getD "").splitOn ";"
  for field in cookies do
    let pair := field.trimAscii.toString
    if pair.startsWith "__Host-pudding=" then
      return (pair.drop "__Host-pudding=".length).toString
  none

def requestPrincipal (root : System.FilePath) (req : Request Body.Stream) : IO (Option Auth.Principal) := do
  let some token := requestToken req | return none
  Auth.authenticate root token

def readTextBody (body : Body.Stream) (limit : Nat) : ContextAsync (Option String) := do
  let mut bytes := ByteArray.empty
  while let some chunk ← body.recv do
    if bytes.size + chunk.data.size > limit then return none
    bytes := bytes ++ chunk.data
  return String.fromUTF8? bytes

private def noCache (builder : Response.Builder) := builder.header! "Cache-Control" "no-store"

private def cookie (token : String) (age : Nat) :=
  s!"__Host-pudding={token}; Path=/; Max-Age={age}; HttpOnly; Secure; SameSite=Strict"

private def accountLayout (body : String) : String :=
  "<!doctype html><html lang=\"en\"><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>Pudding account</title><main><a href=\"/\">Home</a>" ++ body ++ "</main></html>"

private def registerPage (error : Option Auth.RegistrationError := none) := accountLayout <|
  "<h1>Create an account</h1>" ++ (error.map (fun e => "<p role=\"alert\">" ++ e.message ++ "</p>")).getD "" ++
  "<form method=\"post\" action=\"/account/register\"><p><label>Login <input name=\"login\" autocomplete=\"username\" maxlength=\"64\" pattern=\"[A-Za-z0-9_\\-]+\" required></label></p>" ++
  "<p><label>Password (at least 15 characters) <input type=\"password\" name=\"password\" autocomplete=\"new-password\" minlength=\"15\" required></label></p>" ++
  "<button>Create account</button></form><p><a href=\"/account\">Sign in</a></p>"

private def accountPage (p : Option Auth.Principal) (registered : Bool) : String :=
  let body := match p with
    | none => "<h1>Sign in</h1><form method=\"post\" action=\"/account/login\"><label>Login <input name=\"login\" autocomplete=\"username\" required></label><label>Password <input type=\"password\" name=\"password\" autocomplete=\"current-password\" required></label><button>Sign in</button></form><p><a href=\"/account/register\">Create an account</a></p>"
    | some actor => "<h1>Your account</h1><p>Signed in as " ++ actor.user.login ++ ".</p><form method=\"post\" action=\"/account/logout\"><button>Sign out</button></form>"
  accountLayout ((if registered then "<p>Account created. Sign in with your new login.</p>" else "") ++ body)

private def adminCommand (j : Lean.Json) : Except String Auth.Administration := do
  let name ← j.getObjValAs? String "login"
  match ← j.getObjValAs? String "op" with
  | "add" => return .add name (← j.getObjValAs? Auth.Role "role") (← j.getObjValAs? String "password")
  | "password" => return .update name (.password (← j.getObjValAs? String "password"))
  | "role" => return .update name (.role (← j.getObjValAs? Auth.Role "role"))
  | "disable" => return .update name (.enabled false)
  | "enable" => return .update name (.enabled true)
  | _ => throw "Unknown operation"

def accountEndpoint (root : System.FilePath) : Endpoint := fun parts req => do
  let path := String.intercalate "/" parts.toList
  unless ["account", "account/register", "api/auth/register", "account/login", "account/logout", "api/auth/token", "api/auth/users", "api/auth/me", "api/auth/logout", "api/auth/refresh"].contains path do return none
  unless ← trustedHost req do return some (← Response.forbidden.text "Invalid host")
  if path == "account/register" && req.line.method == .get then
    return some (← (noCache Response.ok).html (registerPage none))
  if path == "api/auth/users" then
    let some token := requestToken req | return some (← Response.unauthorized.text "Sign in required")
    let cmd ← match req.line.method with
      | .get => pure Auth.Administration.list
      | .post =>
        unless header? req (.ofString! "x-pudding-action") == some "users" do
          return some (← Response.forbidden.text "Missing action header")
        let some text ← readTextBody req.body 8192 | return some (← Response.badRequest.text "Invalid account request")
        let .ok cmd := Lean.Json.parse text >>= adminCommand | return some (← Response.badRequest.text "Invalid account request")
        pure cmd
      | _ => return some (← (Response.withStatus .methodNotAllowed).text "Use GET or POST")
    match ← Auth.administer root token cmd with
    | .unauthorized => return some (← Response.unauthorized.text "Sign in required")
    | .forbidden => return some (← Response.forbidden.text "Administrator access required")
    | .invalid => return some (← Response.badRequest.text "Account operation rejected")
    | .ok us => return some (← (noCache Response.ok).json (toJson us).compress)
  if path == "account" || path == "api/auth/me" then
    unless req.line.method == .get do return some (← (Response.withStatus .methodNotAllowed).text "Use GET")
    let p ← requestPrincipal root req
    if path == "account" then return some (← (noCache Response.ok).html (accountPage p (req.line.uri.query.get "registered" == some "1")))
    let some actor := p | return some (← (noCache Response.unauthorized).text "Sign in required")
    return some (← (noCache Response.ok).json (toJson actor.user).compress)
  unless req.line.method == .post do return some (← (Response.withStatus .methodNotAllowed).text "Use POST")
  if path == "api/auth/refresh" then
    let some p ← requestPrincipal root req | return some (← (noCache Response.unauthorized).text "Sign in required")
    let some token ← Auth.refresh root p | return some (← (noCache Response.unauthorized).text "Sign in required")
    -- A browser signed in with the cookie gets a new cookie too.
    let out := if (header? req (.ofString! "authorization")).isSome then noCache Response.ok
      else (noCache Response.ok).header! "Set-Cookie" (cookie token 600)
    return some (← out.json (Lean.Json.mkObj [("access_token", token),
      ("token_type", "Bearer"), ("expires_in", toJson (600 : Nat))]).compress)
  let browser := path.startsWith "account/"
  if browser && !(← sameOrigin req) then return some (← Response.forbidden.text "Invalid request origin")
  if path.endsWith "/logout" then
    unless browser || (header? req (.ofString! "authorization")).isSome do
      return some (← Response.forbidden.text "Bearer token required")
    if let some actor ← requestPrincipal root req then Auth.logout root actor
    let out := (noCache Response.ok).header! "Set-Cookie" (cookie "" 0)
    return some (← out.text "Signed out")
  let some text ← readTextBody req.body 8192 | return some (← Response.badRequest.text "Invalid credentials request")
  let credentials : Option (String × String) := do
    if browser then
      let form ← RequestTarget.parse? ("/?" ++ text)
      return (← form.query.get "login", ← form.query.get "password")
    else
      guard (header? req (.ofString! "content-type") == some "application/json")
      let j ← (Lean.Json.parse text).toOption
      return (← (j.getObjValAs? String "login").toOption, ← (j.getObjValAs? String "password").toOption)
  let some (name, password) := credentials | return some (← Response.badRequest.text "Invalid credentials request")
  if path == "account/register" || path == "api/auth/register" then
    match ← Auth.register root name password with
    | .ok u =>
      if browser then
        return some (← ((noCache (Response.withStatus .seeOther)).header! "Location" "/account?registered=1").text "")
      return some (← (noCache Response.created).json (toJson u).compress)
    | .error e =>
      let status := match e with
        | .duplicate => Status.conflict
        | .throttled => Status.tooManyRequests
        | _ => Status.badRequest
      let out := noCache (Response.withStatus status)
      let out := if e == .throttled then out.header! "Retry-After" "60" else out
      if browser then return some (← out.html (registerPage (some e)))
      return some (← out.json (Lean.Json.mkObj [("error", toJson e.message)]).compress)
  match ← Auth.login root name password with
  | .denied => return some (← (noCache Response.unauthorized).text "Invalid login or password")
  | .throttled => return some (← ((noCache (Response.withStatus .tooManyRequests)).header! "Retry-After" "60").text "Try again later")
  | .success u token =>
    if browser then
      return some (← (((noCache (Response.withStatus .seeOther)).header! "Set-Cookie" (cookie token 600)).header! "Location" "/account").text "")
    return some (← (noCache Response.ok).json (Lean.Json.mkObj [("access_token", token),
      ("token_type", "Bearer"), ("expires_in", toJson (600 : Nat)), ("user", toJson u)]).compress)

/-- Let pages served from other origins call the API with bearer tokens. The allowed origins are listed in
`PUDDING_CORS_ORIGINS`, such as `https://app.example.com`. Cookies are never sent across origins, so those
pages must sign in with `POST /api/auth/token` and send `Authorization: Bearer …`. -/
def withCors (endpoint : Endpoint) : Endpoint := fun parts req => do
  let origin := header? req (.ofString! "origin")
  let origins ← envList "PUDDING_CORS_ORIGINS"
  let allowed := origin.any origins.contains
  if parts[0]? != some "api" || !allowed then return ← endpoint parts req
  let o := origin.getD ""
  if req.line.method == .options then
    let b := ((((Response.withStatus .noContent).header! "Access-Control-Allow-Origin" o).header! "Vary" "Origin").header!
      "Access-Control-Allow-Methods" "GET, POST, OPTIONS").header! "Access-Control-Allow-Headers" "Authorization, Content-Type"
    return some (← (b.header! "Access-Control-Max-Age" "600").text "")
  let some r ← endpoint parts req | return none
  let headers := (r.line.headers.insert! "Access-Control-Allow-Origin" o).insert! "Vary" "Origin"
  return some { r with line := { r.line with headers } }

end Pudding.Web
