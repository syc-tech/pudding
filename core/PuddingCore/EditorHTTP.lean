import PuddingCore.Room
import PuddingCore.AuthHTTP
import PuddingCore.EditorAssets
import PuddingCore.AssetVersion
import PuddingCore.Base64
import Std.Sync.Mutex
import Std.Sync.Notify

/-! The editor's HTTP endpoints. A browser opens `GET /api/editor/NOTEBOOK/events`, a long response of
protocol buffer events, each after its length, and sends its changes with
`POST /api/editor/NOTEBOOK/submit`. `GET /editor/NOTEBOOK` is the editor itself, and its scripts are built
into this program. Every request needs a signed-in user; changing a notebook needs an editor. -/

namespace Pudding.Editor
open Std Http Async Lean Web

/-- The notebooks open for editing, and the users who own each browser's site number. -/
structure Open where
  rooms : Std.HashMap String Room.Room := {}
  owners : Std.HashMap (String × Nat) String := {}

/-- The open rooms, and what wakes every event stream when any room has new events. They are made on
first use, since `initialize` needs a default value and these types have none. -/
initialize shared : IO.Ref (Option (Std.Mutex Open × Std.Notify)) ← IO.mkRef none

def sharedState : IO (Std.Mutex Open × Std.Notify) := do
  let made := (← Std.Mutex.new {}, ← Std.Notify.new)
  shared.modifyGet fun
    | some s => (s, some s)
    | none => (made, some made)

def openRooms : IO (Std.Mutex Open) := return (← sharedState).1
def roomsChanged : IO Std.Notify := return (← sharedState).2

def nowMs : IO Nat := return (← IO.monoMsNow)

def validNotebook (s : String) : Bool := Room.validNotebook s

/-- The room for a notebook, loading it if it is not open. -/
def withRoom (root : System.FilePath) (notebook : String) (f : Room.Room → IO (Room.Room × α)) : IO α := do
  (← openRooms).atomically do
    let st ← get
    let room ← match st.rooms.get? notebook with
      | some r => pure r
      | none => Room.load root notebook
    let (room, out) ← f room
    set { st with rooms := st.rooms.insert notebook room }
    return out

/-- Save every room whose edits have paused, about three times a second. -/
def saver (_root : System.FilePath) : IO Unit := do
  repeat
    IO.sleep 300
    let now ← nowMs
    let saved ← (← openRooms).atomically do
      let st ← get
      let mut rooms := st.rooms
      let mut any := false
      for (name, room) in st.rooms.toList do
        if Room.due room now then
          rooms := rooms.insert name (← Room.save room "editor")
          any := true
      set { st with rooms }
      return any
    if saved then (← roomsChanged).notify

/-- Fetch the files a notebook includes that have no copy yet, one at a time, outside the room's lock. -/
def fetchMissing (root : System.FilePath) (notebook : String) : IO Unit := do
  let urls ← withRoom root notebook fun room =>
    let urls := room.missing
    pure ({ room with fetching := urls.foldl (·.insert ·) room.fetching }, urls)
  for url in urls do
    let result ← Include.fetch url
    withRoom root notebook fun room => pure (Room.fetched room url result, ())
    (← roomsChanged).notify

def fetchInBackground (root : System.FilePath) (notebook : String) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) (fetchMissing root notebook)

def frameBytes [Protobuf.ProtoMessage α] (msg : α) : ByteArray :=
  (Wire.frame msg).toOption.getD .empty

/-- The editor's own files, and their types. -/
def assets : List (String × String × String) :=
  let mime := fun (name : String) =>
    if name.endsWith ".js" then "text/javascript" else if name.endsWith ".css" then "text/css"
    else if name.endsWith ".html" then "text/html; charset=utf-8" else "text/plain; charset=utf-8"
  EditorAssets.files.map fun (name, body) => (name, mime name, body)


def version : String := EditorAssets.version

def page (notebook : String) : String :=
  ((((assets.find? (·.1 == "editor.html")).map (·.2.2)).getD "").replace "{{notebook}}" notebook).replace "{{version}}" version

/-- Browsers may only post from a page this server served. -/
def sameOrigin (req : Request Body.Stream) : Bool :=
  let host := (header? req (.ofString! "host")).getD ""
  let origin := (header? req (.ofString! "origin")).getD ""
  !host.isEmpty && (origin == "http://" ++ host || origin == "https://" ++ host)

def readBytes (body : Body.Stream) (limit : Nat) : ContextAsync (Option ByteArray) := do
  let mut bytes := ByteArray.empty
  while let some chunk ← body.recv do
    if bytes.size + chunk.data.size > limit then return none
    bytes := bytes ++ chunk.data
  return some bytes

def editorPage (root : System.FilePath) (req : Request Body.Stream) (notebook : String) : ContextAsync (Option (Response Body.Any)) := do
  unless validNotebook notebook do return some (← Response.notFound.text "No such notebook")
  let some p ← requestPrincipal root req
    | return some (← ((Response.withStatus .seeOther).header! "Location" s!"/account?next=/editor/{notebook}").text "")
  unless ← Auth.canOpen root p.user.id notebook do return some (← Response.notFound.text "No such notebook")
  return some (← Response.ok.html (page notebook))

def notebookApi (root : System.FilePath) (req : Request Body.Stream) (notebook action : String) : ContextAsync (Option (Response Body.Any)) := do
    unless validNotebook notebook do return some (← Response.notFound.text "No such notebook")
    let some p ← requestPrincipal root req | return some (← Response.unauthorized.text "Sign in required")
    -- A notebook in a namespace is hidden from everyone else, so it looks like there is no such notebook.
    unless ← Auth.canOpen root p.user.id notebook do return some (← Response.notFound.text "No such notebook")
    match action, req.line.method with
    | "events", .get =>
      let site ← withRoom root notebook fun room =>
        pure ({ room with nextSite := room.nextSite + 1 }, room.nextSite)
      (← openRooms).atomically (modify fun st => { st with owners := st.owners.insert (notebook, site) p.user.id })
      -- People may have left the notebook's group since it was last open.
      withRoom root notebook fun room => Auth.reading root fun _ c => pure (Room.dropLeavers c room, ())
      fetchInBackground root notebook
      -- Pages may have been taken down elsewhere, such as from the account page.
      let live := (← Room.publicPages root).map (·.path)
      withRoom root notebook fun room =>
        let kept := room.published.filter live.contains
        pure (if kept.size == room.published.size then room else { room with published := kept, metaDirty := true }, ())
      let welcome ← withRoom root notebook fun room =>
        pure (room, (Room.welcome room site, Room.sharingEvent room, room.events.size))
      let builder := (Response.ok.header! "Content-Type" "application/x-protobuf").header! "Cache-Control" "no-store"
      return some (← builder.stream fun stream => do
        stream.send { data := frameBytes welcome.1 ++ frameBytes welcome.2.1 }
        let mut next := welcome.2.2
        repeat
          let wake ← (← roomsChanged).wait
          let events ← withRoom root notebook fun room => pure (room, room.events.extract next room.events.size)
          next := next + events.size
          let mut bytes := ByteArray.empty
          for e in events do bytes := bytes ++ frameBytes e
          if !bytes.isEmpty then stream.send { data := bytes }
          await wake)
    | "submit", .post =>
      unless p.canEdit do return some (← Response.forbidden.text "Editor access required")
      unless sameOrigin req || (header? req (.ofString! "authorization")).isSome do
        return some (← Response.forbidden.text "Invalid request origin")
      unless header? req (.ofString! "content-type") == some "application/x-protobuf" do
        return some (← Response.badRequest.text "Expected application/x-protobuf")
      let some bytes ← readBytes req.body 1000000 | return some (← Response.badRequest.text "Too large")
      let .ok (s : Wire.Submit) := Protobuf.decode bytes | return some (← Response.badRequest.text "Invalid message")
      let owner ← (← openRooms).atomically do return (← get).owners.get? (notebook, s.site.toNat)
      unless owner == some p.user.id do return some (← Response.forbidden.text "Not your site")
      let now ← nowMs
      let allowed ← withRoom root notebook fun room => Auth.reading root fun _ c =>
        match c.write? p.user.id room.notebook with
        | some permission => pure (Room.submit room now s permission, true)
        | none => pure (room, false)
      unless allowed do return some (← Response.forbidden.text "Editor access required")
      (← roomsChanged).notify
      fetchInBackground root notebook
      return some (← (Response.withStatus .noContent).text "")
    | "share", .post =>
      -- Propose sharing publicly, approve or decline. It happens only when every member agrees.
      unless p.canEdit do return some (← Response.forbidden.text "Editor access required")
      unless sameOrigin req || (header? req (.ofString! "authorization")).isSome do
        return some (← Response.forbidden.text "Invalid request origin")
      let some text ← readTextBody req.body 1000 | return some (← Response.badRequest.text "Invalid request")
      let json := (Lean.Json.parse text).toOption.getD .null
      let field := fun (k : String) => (json.getObjValAs? String k).toOption.getD ""
      let action ← match field "action" with
        | "propose" => pure (Room.ShareAction.propose (field "space") (field "page") (field "root"))
        | "approve" => pure .approve
        | "decline" => pure .decline
        | "unpublish" => pure (Room.ShareAction.unpublish (field "page"))
        | _ => return some (← Response.badRequest.text "Expected propose, approve, decline or unpublish")
      let problem ← withRoom root notebook fun room => Auth.reading root fun _ c =>
        match c.write? p.user.id room.notebook with
        | some permission => Room.share root room permission action
        | none => pure (room, some "Editor access required")
      (← roomsChanged).notify
      match problem with
      | some e => return some (← (Response.withStatus .conflict).text e)
      | none => return some (← (Response.withStatus .noContent).text "")
    | "sources", .get =>
      -- Each file the notebook includes: its title and when it was fetched, or why it could not be.
      let list ← withRoom root notebook fun room => pure (room, room.includes.map fun url =>
        match room.sources.get? url, room.failed.get? url with
        | some src, _ => Json.mkObj [("url", url), ("title", src.title), ("fetched", src.fetched), ("blocks", src.blocks.size)]
        | none, some e => Json.mkObj [("url", url), ("error", e)]
        | none, none => Json.mkObj [("url", url), ("loading", true)])
      return some (← (Response.ok.header! "Cache-Control" "no-store").json (Json.arr list).compress)
    | "source", .get =>
      -- The fetched copy of one included file, as blocks.
      let some url := req.line.uri.query.get "url" | return some (← Response.badRequest.text "Which file?")
      let some src ← withRoom root notebook fun room => pure (room, room.sources.get? url)
        | return some (← Response.notFound.text "Not fetched")
      let msg : Wire.Composed := { row := url, blocks := src.blocks.map (Wire.ofValue ∘ PuddingDB.encode) }
      return some (← (Response.ok.header! "Content-Type" "application/x-protobuf").fromBytes ((Protobuf.encode msg).toOption.getD .empty))
    | "refresh", .post =>
      -- Fetch an included file again. If it changed, approvals to share start over.
      unless p.canEdit do return some (← Response.forbidden.text "Editor access required")
      unless sameOrigin req || (header? req (.ofString! "authorization")).isSome do
        return some (← Response.forbidden.text "Invalid request origin")
      let some url := req.line.uri.query.get "url" | return some (← Response.badRequest.text "Which file?")
      let included ← withRoom root notebook fun room => pure (room, room.includes.contains url)
      unless included do return some (← Response.notFound.text "This notebook does not include that file")
      let result ← Include.fetch url
      withRoom root notebook fun room => pure (Room.fetched room url result, ())
      (← roomsChanged).notify
      match result with
      | .ok _ => return some (← (Response.withStatus .noContent).text "")
      | .error e => return some (← (Response.withStatus .badGateway).text e)
    | "compose", .get =>
      let some row := req.line.uri.query.get "row" | return some (← Response.badRequest.text "Which row?")
      let blocks ← withRoom root notebook fun room => pure (room, Room.compose room row)
      let msg : Wire.Composed := { row, blocks := blocks.map (Wire.ofValue ∘ PuddingDB.encode) }
      let body := (Protobuf.encode msg).toOption.getD .empty
      return some (← (Response.ok.header! "Content-Type" "application/x-protobuf").fromBytes body)
    | _, _ => return some (← (Response.withStatus .methodNotAllowed).text "Not allowed")


def endpoint (root : System.FilePath) : Endpoint := fun parts req => do
  match parts.toList with
  | ["_pudding", file] =>
    let some (_, mime, body) := assets.find? (·.1 == file) | return none
    -- A versioned address never changes, so it can be kept; others are checked again each time.
    let cache := if (req.line.uri.query.get "v").isSome then "public, max-age=31536000, immutable" else "no-cache"
    return some (← ((Response.ok.header! "Content-Type" mime).header! "Cache-Control" cache).fromBytes body.toUTF8)
  | ["_pudding", "fonts", file] =>
    let some (_, body) := EditorAssets.fonts.find? (·.1 == file) | return none
    return some (← ((Response.ok.header! "Content-Type" "font/woff2").header! "Cache-Control" "public, max-age=86400").fromBytes (Base64.decode body))
  | ["editor"] =>
    -- The notebooks this user can open, and a way to start one.
    let some p ← requestPrincipal root req
      | return some (← ((Response.withStatus .seeOther).header! "Location" "/account?next=/editor").text "")
    let head ← PuddingDB.History.Version.current root
    let all ← match head.log, head.commit with
      | some log, some commit => do
        pure <| (← PuddingDB.Repo.scopes log commit).filterMap fun s =>
          if s.startsWith "notes/" then some (s.drop 6).toString else none
      | _, _ => pure #[]
    let mut open_ := #[]
    for n in all do
      if validNotebook n && (← Auth.canOpen root p.user.id n) then open_ := open_.push n
    let names := open_.qsort fun a b => Room.notebookSpace a < Room.notebookSpace b || (Room.notebookSpace a == Room.notebookSpace b && a < b)
    let items := String.join (names.toList.map fun n =>
      let space := Room.notebookSpace n
      s!"<li><a href=\"/editor/{escHtml n}\">{escHtml n}<span>" ++
        (if space.isEmpty then "Everyone on this site" else s!"Only /{escHtml space}") ++ "</span></a></li>")
    let spaces := (← Auth.namespaces root p.user).filter (!·.isEmpty)
    let options := String.join (spaces.toList.map fun sp => s!"<option value=\"{escHtml sp}/\">/{escHtml sp}/ — only {if sp == p.user.login then "you" else "the group"}</option>")
    return some (← Response.ok.html (accountLayout "Notebooks" (signedIn := true) <|
      "<h1>Notebooks</h1><p class=\"lede\">Outlines of Markdown, math and diagrams that you can edit together.</p>" ++
      (if names.isEmpty then "<p class=\"hint\">There are no notebooks yet. Start one below.</p>" else "<ul class=\"links\">" ++ items ++ "</ul>") ++
      "<form onsubmit=\"location.href='/editor/'+this.space.value+encodeURIComponent(this.name.value);return false\">" ++
      "<div class=\"field\"><label for=\"name\">New notebook</label>" ++
      "<div class=\"pair\"><select id=\"space\" name=\"space\" aria-label=\"Who can open it\">" ++ options ++
      "<option value=\"\">Everyone on this site</option></select>" ++
      "<input id=\"name\" name=\"name\" pattern=\"[A-Za-z0-9_-]+\" maxlength=\"64\" placeholder=\"my-notes\" aria-describedby=\"name-hint\" required></div>" ++
      "<span class=\"hint\" id=\"name-hint\">Letters, digits, hyphens and underscores. A notebook in your or a group's namespace is open only to you or the group.</span></div>" ++
      "<button class=\"primary\">Start writing</button></form>"))
  | ["editor", notebook] => editorPage root req notebook
  | ["editor", space, name] => editorPage root req (space ++ "/" ++ name)
  | ["api", "editor", "namespaces"] =>
    -- Where the signed-in user may publish: their own namespace, their groups', and "" (global) for admins.
    let some p ← requestPrincipal root req | return some (← Response.unauthorized.text "Sign in required")
    return some (← Response.ok.json (Lean.toJson (← Auth.namespaces root p.user)).compress)
  | ["api", "editor", notebook, action] => notebookApi root req notebook action
  | ["api", "editor", space, name, action] => notebookApi root req (space ++ "/" ++ name) action
  | _ => return none

end Pudding.Editor
