import PuddingCore.Auth
import PuddingCore.Room
import PuddingCore.Server
import PuddingCore.AssetVersion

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

def escHtml (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

/-- Where to go after signing in: a path on this site, or the notebooks. -/
def safeNext (next : Option String) : String :=
  match next with
  | some n => if n.startsWith "/" && !n.startsWith "//" && !n.contains '\\' && n.length < 512 then n else "/editor"
  | none => "/editor"

private def encodeNext (next : String) : String :=
  String.join (next.toList.map fun c =>
    if c.isAlphanum || "/-_.~".contains c then c.toString
    else String.join ((String.singleton c).toUTF8.toList.map fun b =>
      "%" ++ (if b < 16 then "0" else "") ++ (String.ofList (Nat.toDigits 16 b.toNat)).toUpper))

/-- Show and hide passwords, and count a new password's characters. -/
private def accountScript : String :=
  "<script>for(const b of document.querySelectorAll('.reveal'))b.addEventListener('click',()=>{const i=b.previousElementSibling;" ++
  "const show=i.type==='password';i.type=show?'text':'password';b.textContent=show?'Hide':'Show';b.setAttribute('aria-pressed',show);i.focus()});" ++
  "for(const c of document.querySelectorAll('.count')){const i=document.getElementById(c.dataset.for);" ++
  "const u=()=>{const n=[...i.value].length;c.textContent=n+' of 15 characters';c.classList.toggle('enough',n>=15)};i.addEventListener('input',u);u()}</script>"

def accountLayout (title body : String) (signedIn : Bool := false) : String :=
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
  "<title>" ++ escHtml title ++ " · Pudding</title><link rel=\"stylesheet\" href=\"/_pudding/account.css?v=" ++ EditorAssets.version ++ "\"></head>" ++
  "<body><header class=\"top\"><a class=\"brand\" href=\"/\">Pudding</a><nav><a href=\"/editor\">Notebooks</a>" ++
  (if signedIn then "<a href=\"/cateye\">Diagrams</a><a href=\"/account\">Account</a>" else "") ++ "</nav></header>" ++
  "<main><div class=\"card\">" ++ body ++ "</div></main>" ++ accountScript ++ "</body></html>"

private def notice (kind text : String) : String := s!"<p class=\"notice {kind}\" role=\"{if kind == "error" then "alert" else "status"}\">{text}</p>"

private def passwordInput (id autocomplete : String) (extra : String := "") : String :=
  s!"<div class=\"password\"><input id=\"{id}\" type=\"password\" name=\"password\" autocomplete=\"{autocomplete}\" required{extra}>" ++
  "<button type=\"button\" class=\"reveal\" aria-pressed=\"false\" aria-label=\"Show password\">Show</button></div>"

private def signInPage (next : String) (flash : Option (String × String) := none) (login := "") : String :=
  accountLayout "Sign in" <|
  "<h1>Sign in</h1><p class=\"lede\">Welcome back. Sign in to read and edit notebooks.</p>" ++
  (flash.map fun (kind, text) => notice kind text).getD "" ++
  "<form method=\"post\" action=\"/account/login\">" ++
  s!"<input type=\"hidden\" name=\"next\" value=\"{escHtml next}\">" ++
  s!"<div class=\"field\"><label for=\"login\">Login</label><input id=\"login\" name=\"login\" value=\"{escHtml login}\" autocomplete=\"username\" autocapitalize=\"none\" spellcheck=\"false\" required{if login.isEmpty then " autofocus" else ""}></div>" ++
  "<div class=\"field\"><label for=\"password\">Password</label>" ++ passwordInput "password" "current-password" (if login.isEmpty then "" else " autofocus") ++ "</div>" ++
  "<button class=\"primary\">Sign in</button></form>" ++
  s!"<p class=\"switch\">New here? <a href=\"/account/register?next={encodeNext next}\">Create an account</a></p>"

private def registerPage (next : String) (error : Option Auth.RegistrationError := none) (login := "") : String :=
  accountLayout "Create an account" <|
  "<h1>Create an account</h1><p class=\"lede\">New accounts can read every notebook. An administrator can let you edit.</p>" ++
  (error.map fun e => notice "error" e.«message»).getD "" ++
  "<form method=\"post\" action=\"/account/register\">" ++
  s!"<input type=\"hidden\" name=\"next\" value=\"{escHtml next}\">" ++
  "<div class=\"field\"><label for=\"login\">Login</label>" ++
  s!"<input id=\"login\" name=\"login\" value=\"{escHtml login}\" autocomplete=\"username\" autocapitalize=\"none\" spellcheck=\"false\" maxlength=\"64\" pattern=\"[A-Za-z0-9_\\-]+\" aria-describedby=\"login-hint\" required autofocus>" ++
  "<span class=\"hint\" id=\"login-hint\">Letters, digits, hyphens and underscores.</span></div>" ++
  "<div class=\"field\"><label for=\"password\">Password</label>" ++
  passwordInput "password" "new-password" " minlength=\"15\" aria-describedby=\"password-hint\"" ++
  "<span class=\"hint\" id=\"password-hint\">At least 15 characters. A few unrelated words make a strong one. " ++
  "<span class=\"count\" data-for=\"password\"></span></span></div>" ++
  "<button class=\"primary\">Create account</button></form>" ++
  s!"<p class=\"switch\">Already have an account? <a href=\"/account?next={encodeNext next}\">Sign in</a></p>"

/-- A form that posts one action, as a small button. -/
private def actionButton (action label : String) (fields : List (String × String) := []) (cls := "link") : String :=
  s!"<form class=\"inline\" method=\"post\" action=\"{action}\">" ++
  String.join (fields.map fun (k, v) => s!"<input type=\"hidden\" name=\"{k}\" value=\"{escHtml v}\">") ++
  s!"<button class=\"{cls}\">{label}</button></form>"

/-- An open proposal: what it would change, who has yet to agree, and what this person can do about it. -/
private def proposalItem (root : System.FilePath) (actor : Auth.Principal)
    (p : Auth.Proposal) (asks waiting : Array String) : IO String := do
  let author ← Auth.loginOf root p.author
  let change ← Auth.describe' root p
  let mut waitingFor := #[]
  for id in waiting do waitingFor := waitingFor.push (← Auth.loginOf root id)
  let status := if waiting.isEmpty then "" else s!" Waiting for {escHtml (", ".intercalate waitingFor.toList)}."
  let me := actor.user.id
  let act := s!"/account/proposals/{p.id}"
  let actions :=
    (if waiting.contains me then actionButton act "Approve" [("action", "approve")] ++ actionButton act "Decline" [("action", "decline")]
     else if p.author == me then actionButton act "Withdraw" [("action", "decline")]
     else if asks.contains me then "<span class=\"role\">You approved</span>" else "")
  return s!"<li><span>{escHtml author} proposed {escHtml change}.{status}</span><span class=\"actions\">{actions}</span></li>"

/-- A group, with its members and its open proposals. Any member may propose a change; it takes effect when
everyone it asks has approved. Anyone may leave. -/
private def groupCard (root : System.FilePath) (actor : Auth.Principal) (g : Auth.Group)
    (proposals : Array (Auth.Proposal × Array String × Array String)) : IO String := do
  let url := s!"/account/groups/{g.name}"
  let mut people := ""
  for id in g.members do
    let login ← Auth.loginOf root id
    let actions := if id == actor.user.id then actionButton url "Leave" [("action", "leave")] else ""
    people := people ++ s!"<li><span>{escHtml login}</span><span class=\"actions\">{actions}</span></li>"
  let mut open_ := ""
  for (p, asks, waiting) in proposals.filter (·.1.group == g.name) do
    open_ := open_ ++ (← proposalItem root actor p asks waiting)
  let openList := if open_.isEmpty then "" else s!"<h4>Proposed</h4><ul class=\"people\">{open_}</ul>"
  let add := s!"<form class=\"inline\" method=\"post\" action=\"{url}\"><input type=\"hidden\" name=\"action\" value=\"add\">" ++
    "<input name=\"login\" placeholder=\"login\" aria-label=\"Login to propose adding\" autocapitalize=\"none\" required><button class=\"secondary\">Propose adding</button></form>"
  -- Nobody is removed from a group. Members who want to go on without someone fork it under a new name.
  let fork := s!"<form class=\"inline\" method=\"post\" action=\"{url}\"><input type=\"hidden\" name=\"action\" value=\"fork\">" ++
    "<input name=\"name\" placeholder=\"new-name\" aria-label=\"Name of the new group\" pattern=\"[a-z0-9_\\-]+\" maxlength=\"64\" autocapitalize=\"none\" required>" ++
    "<input name=\"login\" placeholder=\"without (login)\" aria-label=\"Who the new group leaves out\" autocapitalize=\"none\">" ++
    "<button class=\"secondary\">Propose a fork</button></form>"
  return s!"<section class=\"group\"><h3>{escHtml g.name} <a class=\"space\" href=\"/{escHtml g.name}\">/{escHtml g.name}</a></h3><ul class=\"people\">{people}</ul>{openList}{add}{fork}</section>"

private def accountPage (root : System.FilePath) (actor : Auth.Principal) (flash : Option (String × String) := none) : IO String := do
  let login := escHtml actor.user.login
  let role := match actor.user.role with | .admin => "Administrator" | .editor => "Editor" | .reader => "Reader"
  let mine := (← Auth.groups root).filter (·.members.contains actor.user.id)
  let proposals ← Auth.openProposals root
  let mut cards := ""
  for g in mine do cards := cards ++ (← groupCard root actor g proposals)
  -- Proposals about groups this person is not in: asking them to join, or their own request to.
  let mut asked := ""
  for (p, asks, waiting) in proposals.filter fun (p, asks, _) =>
      !mine.any (·.name == p.group) && (asks.contains actor.user.id || p.author == actor.user.id) do
    asked := asked ++ (← proposalItem root actor p asks waiting)
  -- The pages in every namespace this user can publish to, each with a way to take it down.
  let spaces ← Auth.namespaces root actor.user
  let pages := (← Room.publicPages root).filter (spaces.contains <| Room.spaceOf ·.path) |>.qsort (·.path < ·.path)
  let pageItems := String.join (pages.toList.map fun p =>
    let addr := escHtml (p.path.dropEnd 5).toString
    s!"<li><a href=\"/{addr}\">{escHtml p.title}<span>/{addr}</span></a>" ++
    s!"<form method=\"post\" action=\"/account/pages\"><input type=\"hidden\" name=\"path\" value=\"{escHtml p.path}\">" ++
    "<button class=\"link\">Take down</button></form></li>")
  return accountLayout "Your account" (signedIn := true) <|
  "<h1>Your account</h1>" ++ (flash.map fun (kind, text) => notice kind (escHtml text)).getD "" ++
  s!"<div class=\"who\"><span class=\"avatar\" aria-hidden=\"true\">{(login.take 1).toString}</span><div><strong>{login}</strong><br><span class=\"role\">{role}</span></div></div>" ++
  "<ul class=\"links\"><li><a href=\"/editor\">Notebooks<span>" ++
  (if actor.canEdit then "Write, edit together and publish" else "Read notebooks") ++ "</span></a></li>" ++
  s!"<li><a href=\"/{login}\">Your pages<span>Published at /{login}/…</span></a></li></ul>" ++
  (if actor.canEdit then "" else "<p class=\"hint\">You can read notebooks. Ask an administrator if you need to edit.</p>") ++
  (if actor.user.role == .admin then "<p class=\"hint\">As an administrator you can also publish to the site's own addresses, such as /about.</p>" else "") ++
  "<h2>Published pages</h2>" ++
  (if pages.isEmpty then "<p class=\"hint\">Nothing is published where you can publish yet. Share a notebook from the editor.</p>"
   else "<ul class=\"links pages\">" ++ pageItems ++ "</ul>") ++
  "<h2>Groups</h2><p class=\"hint\">A group has its own address for pages, like /physics-club/notes. Its members can publish there. " ++
  "Someone joins only when every member and they agree. Nobody is removed: members who want to go on without someone propose a fork under a new name, which everyone in it must agree to.</p>" ++
  (if asked.isEmpty then "" else s!"<h3>Asked of you</h3><ul class=\"people\">{asked}</ul>") ++
  cards ++
  "<form class=\"inline\" method=\"post\" action=\"/account/groups\"><input type=\"hidden\" name=\"action\" value=\"join\">" ++
  "<input name=\"name\" placeholder=\"group\" aria-label=\"Group to ask to join\" autocapitalize=\"none\" required><button class=\"secondary\">Ask to join</button></form>" ++
  "<form class=\"inline\" method=\"post\" action=\"/account/groups\"><input name=\"name\" placeholder=\"new-group\" aria-label=\"New group name\" " ++
  "pattern=\"[a-z0-9_\\-]+\" maxlength=\"64\" autocapitalize=\"none\" required><button class=\"secondary\">Create group</button></form>" ++
  "<form method=\"post\" action=\"/account/logout\" class=\"signout\"><button class=\"secondary\">Sign out</button></form>"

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
  -- Creating and changing groups, from the account page.
  if parts[0]? == some "account" && parts[1]? == some "groups" && req.line.method == .post then
    unless ← trustedHost req do return some (← Response.forbidden.text "Invalid host")
    unless ← sameOrigin req do return some (← Response.forbidden.text "Invalid request origin")
    let some actor ← requestPrincipal root req | return some (← ((Response.withStatus .seeOther).header! "Location" "/account").text "")
    let some text ← readTextBody req.body 4096 | return some (← Response.badRequest.text "Invalid request")
    let form := (RequestTarget.parse? ("/?" ++ text)).map (·.query)
    let get := fun (k : String) => ((form.bind (·.get k)).getD "").trimAscii.toString
    let joined := fun (r : Except String Bool) => r.map fun done =>
      if done then "Done." else "Proposed. It takes effect when everyone it asks has approved."
    let result ← match parts[2]? with
      | none =>
        if get "action" == "join" then do pure (joined (← Auth.propose root actor (get "name").toLower #[(true, actor.user.login)]))
        else do pure ((← Auth.createGroup root actor (get "name")).map fun g => s!"Created the group {g.name}.")
      | some name =>
        match get "action" with
        | "leave" => do pure ((← Auth.leave root actor name).map fun _ => s!"You left {name}.")
        | "fork" =>
          let without := if (get "login").isEmpty then #[] else #[(false, get "login")]
          do pure (joined (← Auth.propose root actor name without (fork := some (get "name"))))
        | _ => do pure (joined (← Auth.propose root actor name #[(true, get "login")]))
    -- Back to the account page, so reloading it does not send the form again.
    let (kind, text) := match result with
      | .ok m => ("ok", m)
      | .error e => ("error", e)
    return some (← ((noCache (Response.withStatus .seeOther)).header! "Location" s!"/account?{kind}={encodeNext text}").text "")
  -- Approving or declining a proposed change to a group.
  if parts[0]? == some "account" && parts[1]? == some "proposals" && parts.size == 3 && req.line.method == .post then
    unless ← trustedHost req do return some (← Response.forbidden.text "Invalid host")
    unless ← sameOrigin req do return some (← Response.forbidden.text "Invalid request origin")
    let some actor ← requestPrincipal root req | return some (← ((Response.withStatus .seeOther).header! "Location" "/account").text "")
    let some text ← readTextBody req.body 4096 | return some (← Response.badRequest.text "Invalid request")
    let form := (RequestTarget.parse? ("/?" ++ text)).map (·.query)
    let action := ((form.bind (·.get "action")).getD "").trimAscii.toString
    let result ← if action == "approve" then do
        pure ((← Auth.approve root actor parts[2]!).map fun
          | some g => s!"Everyone agreed, so {g.name} has changed."
          | none => "Approved. It takes effect when everyone it asks has approved.")
      else do pure ((← Auth.decline root actor parts[2]!).map fun _ => "Closed the proposal.")
    let (kind, text) := match result with
      | .ok m => ("ok", m)
      | .error e => ("error", e)
    return some (← ((noCache (Response.withStatus .seeOther)).header! "Location" s!"/account?{kind}={encodeNext text}").text "")
  -- Taking a page off the site, from the account page.
  if path == "account/pages" && req.line.method == .post then
    unless ← trustedHost req do return some (← Response.forbidden.text "Invalid host")
    unless ← sameOrigin req do return some (← Response.forbidden.text "Invalid request origin")
    let some actor ← requestPrincipal root req | return some (← ((Response.withStatus .seeOther).header! "Location" "/account").text "")
    let some text ← readTextBody req.body 4096 | return some (← Response.badRequest.text "Invalid request")
    let form := (RequestTarget.parse? ("/?" ++ text)).map (·.query)
    let page := ((form.bind (·.get "path")).getD "").trimAscii.toString
    let (kind, text) ← Auth.reading root fun _ c => do
      match c.publish? actor.user.id (Room.spaceOf page) with
      | none => pure ("error", s!"You cannot take down /{(page.dropEnd 5).toString}.")
      | some permission =>
        match ← Room.unpublishPage root page permission with
        | .ok _ => pure ("ok", s!"Took /{(page.dropEnd 5).toString} off the site.")
        | .error e => pure ("error", e)
    return some (← ((noCache (Response.withStatus .seeOther)).header! "Location" s!"/account?{kind}={encodeNext text}").text "")
  unless ["account", "account/register", "api/auth/register", "account/login", "account/logout", "api/auth/token", "api/auth/users", "api/auth/socket", "api/auth/me", "api/auth/logout", "api/auth/refresh"].contains path do return none
  unless ← trustedHost req do return some (← Response.forbidden.text "Invalid host")
  let nextParam := safeNext (req.line.uri.query.get "next")
  if path == "account/register" && req.line.method == .get then
    return some (← (noCache Response.ok).html (registerPage nextParam))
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
  if path == "api/auth/socket" then
    let some token := requestToken req | return some (← Response.unauthorized.text "Sign in required")
    let some actor ← Auth.authenticate root token | return some (← Response.unauthorized.text "Sign in required")
    unless actor.user.role == .admin do return some (← Response.forbidden.text "Administrator access required")
    match req.line.method with
    | .get => return some (← (noCache Response.ok).json (Lean.Json.mkObj [("open", toJson (← Auth.socketOpen root))]).compress)
    | .post =>
      unless header? req (.ofString! "x-pudding-action") == some "socket" do
        return some (← Response.forbidden.text "Missing action header")
      let some text ← readTextBody req.body 1024 | return some (← Response.badRequest.text "Invalid setting")
      let .ok (opened : Bool) := Lean.Json.parse text >>= (·.getObjValAs? Bool "open")
        | return some (← Response.badRequest.text "Send {\"open\": true} or {\"open\": false}")
      match ← Auth.setSocketOpen root actor.user.login opened (admin := some actor.user.id) with
      | .ok () => return some (← (noCache Response.ok).json (Lean.Json.mkObj [("open", toJson opened)]).compress)
      | .error e => return some (← Response.forbidden.text e)
    | _ => return some (← (Response.withStatus .methodNotAllowed).text "Use GET or POST")
  if path == "account" || path == "api/auth/me" then
    unless req.line.method == .get do return some (← (Response.withStatus .methodNotAllowed).text "Use GET")
    let p ← requestPrincipal root req
    if path == "account" then
      let page ← match p with
        | some actor =>
          let flash := match req.line.uri.query.get "ok", req.line.uri.query.get "error" with
            | some m, _ => some ("ok", m)
            | _, some m => some ("error", m)
            | _, _ => none
          accountPage root actor flash
        | none => pure <|
          let flash := if req.line.uri.query.get "registered" == some "1" then some ("ok", "Account created. Sign in with your new login.")
            else if req.line.uri.query.get "signedout" == some "1" then some ("ok", "You are signed out.") else none
          signInPage nextParam flash
      return some (← (noCache Response.ok).html page)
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
    if browser then
      return some (← (((noCache (Response.withStatus .seeOther)).header! "Set-Cookie" (cookie "" 0)).header! "Location" "/account?signedout=1").text "")
    let out := (noCache Response.ok).header! "Set-Cookie" (cookie "" 0)
    return some (← out.text "Signed out")
  let some text ← readTextBody req.body 8192 | return some (← Response.badRequest.text "Invalid credentials request")
  let next := if browser then safeNext ((RequestTarget.parse? ("/?" ++ text)).bind (·.query.get "next")) else "/editor"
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
        return some (← ((noCache (Response.withStatus .seeOther)).header! "Location" s!"/account?registered=1&next={encodeNext next}").text "")
      return some (← (noCache Response.created).json (toJson u).compress)
    | .error e =>
      let status := match e with
        | .duplicate => Status.conflict
        | .throttled => Status.tooManyRequests
        | _ => Status.badRequest
      let out := noCache (Response.withStatus status)
      let out := if e == .throttled then out.header! "Retry-After" "60" else out
      if browser then return some (← out.html (registerPage next (some e) name))
      return some (← out.json (Lean.Json.mkObj [("error", toJson e.«message»)]).compress)
  match ← Auth.login root name password with
  | .denied =>
    if browser then
      return some (← (noCache Response.unauthorized).html (signInPage next (some ("error", "That login and password do not match. Check them and try again.")) name))
    return some (← (noCache Response.unauthorized).text "Invalid login or password")
  | .throttled =>
    let out := (noCache (Response.withStatus .tooManyRequests)).header! "Retry-After" "60"
    if browser then
      return some (← out.html (signInPage next (some ("error", "Too many attempts. Wait a minute, then try again.")) name))
    return some (← out.text "Try again later")
  | .success u token =>
    if browser then
      return some (← (((noCache (Response.withStatus .seeOther)).header! "Set-Cookie" (cookie token 600)).header! "Location" next).text "")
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
