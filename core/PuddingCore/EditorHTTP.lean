import PuddingCore.Room
import PuddingCore.AuthHTTP
import PuddingCore.EditorAssets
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

def validNotebook (s : String) : Bool := Room.validId s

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

def frameBytes [Protobuf.ProtoMessage α] (msg : α) : ByteArray :=
  (Wire.frame msg).toOption.getD .empty

/-- The editor's own files, and their types. -/
def assets : List (String × String × String) :=
  let mime := fun (name : String) =>
    if name.endsWith ".js" then "text/javascript" else if name.endsWith ".css" then "text/css"
    else if name.endsWith ".html" then "text/html; charset=utf-8" else "text/plain; charset=utf-8"
  EditorAssets.files.map fun (name, body) => ((name.splitOn "/").getLast!, mime name, body)

def page (notebook : String) : String :=
  (((assets.find? (·.1 == "editor.html")).map (·.2.2)).getD "").replace "{{notebook}}" notebook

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

def endpoint (root : System.FilePath) : Endpoint := fun parts req => do
  match parts.toList with
  | ["_pudding", file] =>
    let some (_, mime, body) := assets.find? (·.1 == file) | return none
    return some (← (Response.ok.header! "Content-Type" mime).fromBytes body.toUTF8)
  | ["editor", notebook] =>
    unless validNotebook notebook do return some (← Response.notFound.text "No such notebook")
    return some (← Response.ok.html (page notebook))
  | ["api", "editor", notebook, action] =>
    unless validNotebook notebook do return some (← Response.notFound.text "No such notebook")
    let some p ← requestPrincipal root req | return some (← Response.unauthorized.text "Sign in required")
    match action, req.line.method with
    | "events", .get =>
      let site ← withRoom root notebook fun room =>
        pure ({ room with nextSite := room.nextSite + 1 }, room.nextSite)
      (← openRooms).atomically (modify fun st => { st with owners := st.owners.insert (notebook, site) p.user.id })
      let welcome ← withRoom root notebook fun room => pure (room, (Room.welcome room site, room.events.size))
      let builder := (Response.ok.header! "Content-Type" "application/x-protobuf").header! "Cache-Control" "no-store"
      return some (← builder.stream fun stream => do
        stream.send { data := frameBytes welcome.1 }
        let mut next := welcome.2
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
      withRoom root notebook fun room => pure (Room.submit room now s, ())
      (← roomsChanged).notify
      return some (← (Response.withStatus .noContent).text "")
    | "compose", .get =>
      let some row := req.line.uri.query.get "row" | return some (← Response.badRequest.text "Which row?")
      let blocks ← withRoom root notebook fun room => pure (room, Room.compose room row)
      let msg : Wire.Composed := { row, blocks := blocks.map (Wire.ofValue ∘ PuddingDB.encode) }
      let body := (Protobuf.encode msg).toOption.getD .empty
      return some (← (Response.ok.header! "Content-Type" "application/x-protobuf").fromBytes body)
    | _, _ => return some (← (Response.withStatus .methodNotAllowed).text "Not allowed")
  | _ => return none

end Pudding.Editor
