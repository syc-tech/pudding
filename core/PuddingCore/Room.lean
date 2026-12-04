import PuddingCore.Wire
import PuddingCore.MarkdownFormat
import PuddingDB.History
import PuddingCore.Auth
import PuddingCore.Include
import PuddingCore.Site

/-! A notebook open for editing. The room holds every row of the notebook in memory, with every character
edit made to it, and an ordered list of events that each browser reads from its own position. Edits are
applied in the order the server receives them, and since each row's text is computed from the set of its
edits (`Text.text_eq`), every browser ends with the same text.

The database stores each row as a pointer `row/ID` in the scope `notes/NOTEBOOK`. Its target is the row,
with its body as parsed blocks, and its layout is the body's Markdown layout, so the row's exact text is
kept. Changed rows are saved together, after a pause in editing or at least every few seconds. -/

namespace Pudding.Room
open PuddingDB PuddingDB.History PuddingDB.Repo

def scopeOf (notebook : String) : String := "notes/" ++ notebook
def pointerOf (id : String) : String := "row/" ++ id

def validId (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 64 && s.all fun c => c.isAlphanum || c == '-' || c == '_'

/-- A notebook's name: `NAME` for the whole site's, or `SPACE/NAME` in a user's or group's namespace. -/
def validNotebook (s : String) : Bool :=
  match s.splitOn "/" with
  | [name] => validId name
  | [space, name] => Auth.validName space && validId name
  | _ => false

/-- The namespace a notebook belongs to, or "" for the whole site's. -/
def notebookSpace (s : String) : String :=
  match s.splitOn "/" with
  | [space, _] => space
  | _ => ""

structure LiveRow where
  parent : String
  rank : List Nat
  name : Option String
  edits : Array Text.Edit := #[]
  known : Std.HashSet Text.Id := {}
  text : String := ""
  /-- The parsed body, as a database value, and its Markdown layout. -/
  blocks : Value := .seq #[]
  layout : Option MarkdownFormat.Layout := some .dflt
  deriving Inhabited

/-- A proposal to share the notebook publicly. Approvals are for the content as it was when given, so an
edit before everyone agrees clears them. -/
structure Proposal where
  proposer : String
  /-- A hash of the page the approvals are for. -/
  content : String
  approvals : Array String
  /-- The namespace: a user's or group's name, or "" for the global one. -/
  space : String
  page : String
  /-- The row the page shows, with everything below it, or "" for the whole notebook. -/
  root : String
  deriving Inhabited, BEq, Encode, Decode

structure Room where
  root : System.FilePath
  notebook : String
  /-- The version the rows were last saved in or loaded from. -/
  base : String
  rows : Std.HashMap String LiveRow := {}
  events : Array Wire.Event := #[]
  nextSite : Nat := 1
  dirty : Std.HashSet String := {}
  /-- When the first unsaved change and the last change were made, in milliseconds. -/
  firstChange : Nat := 0
  lastChange : Nat := 0
  /-- Everyone who has edited the notebook, by user id and login. Sharing it publicly needs all of them. -/
  members : Array (String × String) := #[]
  proposal : Option Proposal := none
  /-- The addresses of the pages this notebook published, such as `ada/notes.html`. -/
  published : Array String := #[]
  /-- Copies of the files the notebook includes, by URL, and why the ones that could not be fetched failed. -/
  sources : Std.HashMap String Include.Source := {}
  failed : Std.HashMap String String := {}
  /-- Files being fetched now, so each is fetched once. -/
  fetching : Std.HashSet String := {}
  /-- The sharing state changed and is not saved yet. -/
  metaDirty : Bool := false

/-- Parse a row's text into blocks with their layout. -/
def LiveRow.reparse (r : LiveRow) : LiveRow :=
  let text := Text.text r.edits.toList
  let (blocks, layout) := MarkdownFormat.format.parse text
  { r with text, blocks, layout }

def LiveRow.row (r : LiveRow) : Outline.Row :=
  ⟨r.parent, r.rank, r.name, ((decode r.blocks : Except String (Array Block)).toOption.getD #[])⟩

def LiveRow.place (id : String) (r : LiveRow) : Wire.Place :=
  { id, parent := r.parent, rank := r.rank.toArray.map (·.toUInt64), name := r.name }

/-- Load a notebook's rows from the current version. -/
def load (root : System.FilePath) (notebook : String) : IO Room := do
  let head ← Version.current root
  let mut room : Room := { root, notebook, base := head.id }
  if let (some log, some commit) := (head.log, head.commit) then
    for (name, t) in ← pointers log commit (scopeOf notebook) do
      if name == "meta/members" then
        room := { room with members := (decode t.value : Except String (Array (String × String))).toOption.getD #[] }
        continue
      if name == "meta/proposal" then
        room := { room with proposal := (decode t.value : Except String Proposal).toOption }
        continue
      if name == "meta/sources" then
        let got := (decode t.value : Except String (Array Include.Source)).toOption.getD #[]
        room := { room with sources := Std.HashMap.ofList (got.toList.map fun s => (s.url, s)) }
        continue
      if name == "meta/published" then
        room := { room with published := (decode t.value : Except String (Array String)).toOption.getD #[] }
        continue
      let some id := (name.dropPrefix "row/").toString |> fun s => if name.startsWith "row/" then some s else none
        | continue
      let .ok (row : Outline.Row) := decode t.value | continue
      let layout := t.layout.bind fun l => (decode l : Except String (Option MarkdownFormat.Layout)).toOption
      let text := (MarkdownFormat.format.print (encode row.body) (layout.getD (some .dflt))).getD ""
      let edits := (Text.ofString text).toArray
      let known := Std.HashSet.ofList (edits.toList.filterMap fun | .insert i .. => some i | _ => none)
      let live : LiveRow := { parent := row.parent, rank := row.rank, name := row.name, edits, known }
      room := { room with rows := room.rows.insert id live.reparse }
  return room

@[instance_reducible] def blockSchema : HasSchema (Array Block) := by pudding_schema

/-- Everything a newly connected browser needs: its site number, the rows and the type of blocks. -/
def welcome (room : Room) (site : Nat) : Wire.Event :=
  let rows := room.rows.toArray.qsort (·.1 < ·.1) |>.map fun (id, r) =>
    ({ place := some (r.place id), text := Wire.ofEdits r.edits.toList,
       blocks := match r.blocks with | .seq bs => bs.map Wire.ofValue | _ => #[] } : Wire.RowState)
  { kind := some (.welcome { site := site.toUInt64, version := room.base, rows, blocks := some (Wire.ofSchema blockSchema.schema) }) }

/-- Who has approved, and the state of sharing, for browsers. -/
def sharingEvent (room : Room) (news : String := "") (pages : Array String := #[]) : Wire.Event :=
  let approvals := (room.proposal.map (·.approvals)).getD #[]
  let proposer := (room.proposal.bind fun p => (room.members.find? (·.1 == p.proposer)).map (·.2)).getD ""
  let members : Array Wire.Member := room.members.map fun (id, login) => { id, login, approved := approvals.contains id }
  let (space, page, root) := (room.proposal.map fun p => (p.space, p.page, p.root)).getD ("", "", "")
  let published := room.published.map fun p => (p.dropEnd 5).toString
  let sharing : Wire.Sharing := { members, proposed := room.proposal.isSome, proposer, news, pages, space, page, root, published }
  { kind := some (.sharing sharing) }

/-- The content of a page as it would be shared. -/
def contentHash (page : Page) : String := toString (hash (encode page))

/-- A row and everything below it, composed. -/
def compose (room : Room) (id : String) : Array Block :=
  let rows : Outline.Rows := ⟨Std.TreeMap.ofList (room.rows.toList.map fun (k, r) => (k, r.row))⟩
  Include.expand room.sources (rows.compose id)

/-- Where a page is on the site: `SPACE/PAGE`, or `PAGE` in the global namespace. -/
def pathOf (space page : String) : String := (if space.isEmpty then page else space ++ "/" ++ page) ++ ".html"

/-- A page of the notebook: one row with everything below it, or every top-level row in order. The title is
the first heading, or else the page's name. -/
def pageOf (room : Room) (space page root : String) : Page :=
  let tops := room.rows.toArray.filter (·.2.parent.isEmpty) |>.qsort (fun a b => Outline.before (a.1, a.2.row) (b.1, b.2.row))
  let blocks := if root.isEmpty then tops.foldl (fun acc (id, _) => acc ++ compose room id) #[] else compose room root
  let title := (blocks.findSome? fun | .heading _ xs => some (String.join (xs.toList.map Inline.plain)) | _ => none).getD page
  ⟨pathOf space page, title, blocks⟩

/-- The page a proposal would publish. -/
def proposed (room : Room) (p : Proposal) : Page := pageOf room p.space p.page p.root

/-- What a refused change to one address means to the person who made it. -/
private def refused (path : String) : Rejection → String
  | .conflict .. => s!"Someone else changed /{(path.dropEnd 5).toString} at the same moment. Look at it again, then try again."
  | e => s!"{repr e}"

/-- The namespace of a page's address: the part before the first `/`, or "" for the global one. -/
def spaceOf (path : String) : String :=
  match path.splitOn "/" with
  | [_] => ""
  | space :: _ => space
  | [] => ""

private def move (root : System.FilePath) (author : String) (head : Version) (path what : String)
    (target : Option Target) : IO (Except String String) := do
  if (← head.pointer? publicScope path) == target then return .ok head.id
  let tx : Transaction := { base := head.id, «message» := what, changes := #[], moves := some #[⟨publicScope, path, target⟩] }
  return (← publish root author tx).mapError (refused path)

/-- Move the pointer at one address, starting from the version `head`. Only that address changes. If
someone else has changed it since `head`, this is refused rather than merged (`Repo.merge_one_move`). -/
def moveAddress {σ : Type} {c : Auth.Current σ} (root : System.FilePath) (head : Version) (path : String)
    (permission : Auth.Publish c (spaceOf path)) (what : String) (target : Option Target) : IO (Except String String) :=
  move root permission.user head path what target

/-- Put a page on the site, replacing any page at the same address. No other page changes. -/
def publishPage {σ : Type} {c : Auth.Current σ} (root : System.FilePath) (page : Page)
    (permission : Auth.Publish c (spaceOf page.path)) : IO (Except String String) := do
  if let .error e := page.checkedPath then return .error e
  moveAddress root (← Version.current root) page.path permission s!"Publish {page.path}" (some (Site.target page))

/-- Every page on the site. -/
def publicPages (root : System.FilePath) : IO (Array Page) := do
  Site.pages (← Version.current root)

/-- Take a page off the site. -/
def unpublishPage {σ : Type} {c : Auth.Current σ} (root : System.FilePath) (path : String)
    (permission : Auth.Publish c (spaceOf path)) : IO (Except String String) := do
  moveAddress root (← Version.current root) path permission s!"Unpublish {path}" none

/-- After an edit: approvals were for the old content, so they no longer count. -/
def contentChanged (room : Room) : Room :=
  match room.proposal with
  | some p =>
    let now := contentHash (proposed room p)
    if p.content == now || p.approvals.isEmpty then room
    else
      let room := { room with proposal := some { p with content := now, approvals := #[] }, metaDirty := true }
      { room with events := room.events.push (sharingEvent room "The notebook changed, so everyone needs to approve again.") }
  | none => room

/-- The blocks of a row, as the browser receives them. -/
def LiveRow.wireBlocks (r : LiveRow) : Array Wire.Value :=
  match r.blocks with | .seq bs => bs.map Wire.ofValue | _ => #[]

/-- Every URL some row includes. -/
def Room.includes (room : Room) : Array String :=
  (room.rows.toArray.flatMap fun (_, r) => Include.urls r.row.body).toList.eraseDups.toArray

/-- Included files with no copy yet, that have not failed. -/
def Room.missing (room : Room) : Array String :=
  room.includes.filter fun u => !room.sources.contains u && !room.failed.contains u && !room.fetching.contains u

/-- A file was fetched, or could not be. The rows that include it are sent again so browsers show it, and
since the content may have changed, approvals to share it start over. -/
def fetched (room : Room) (url : String) (result : Except String Include.Source) : Room :=
  let room := match result with
    | .ok src => { room with sources := room.sources.insert url src, failed := room.failed.erase url, metaDirty := true }
    | .error e => { room with failed := room.failed.insert url e }
  let room := { room with fetching := room.fetching.erase url }
  let users := room.rows.toArray.filter fun (_, r) => (Include.urls r.row.body).contains url
  let events := users.foldl (fun es (id, r) => es.push { kind := some (.rendered { row := id, blocks := r.wireBlocks }) }) room.events
  contentChanged { room with events }

/-- Whether `id` is `ancestor` or below it. -/
partial def below (rows : Std.HashMap String LiveRow) (id ancestor : String) (fuel := 10000) : Bool :=
  if id == ancestor then true
  else match fuel, rows.get? id with
    | n + 1, some r => !r.parent.isEmpty && below rows r.parent ancestor n
    | _, _ => false

def goodRank (rank : List Nat) : Bool := !rank.isEmpty && rank.getLast? != some 0

def checkPlace (rows : Std.HashMap String LiveRow) (p : Wire.Place) : Except String Unit := do
  unless validId p.id do throw s!"invalid row id {p.id}"
  unless p.parent.isEmpty || rows.contains p.parent do throw s!"no row {p.parent}"
  unless goodRank (p.rank.toList.map (·.toNat)) do throw "invalid rank"
  if let some n := p.name then unless Markdown.validName n do throw s!"invalid name {n}"

/-- Apply one change. Returns the rows and the rows whose text changed. -/
def applyChange (rows : Std.HashMap String LiveRow) (c : Wire.Change) :
    Except String (Std.HashMap String LiveRow × Array String × Array String) := do
  match c.kind with
  | some (.add p) =>
    if rows.contains p.id then throw s!"row {p.id} exists"
    checkPlace rows p
    return (rows.insert p.id ({ parent := p.parent, rank := p.rank.toList.map (·.toNat), name := p.name } : LiveRow).reparse,
      #[p.id], #[])
  | some (.move p) =>
    let some r := rows.get? p.id | throw s!"no row {p.id}"
    checkPlace rows p
    if !p.parent.isEmpty && below rows p.parent p.id then throw "a row cannot be moved into itself"
    return (rows.insert p.id { r with parent := p.parent, rank := p.rank.toList.map (·.toNat), name := p.name },
      #[p.id], #[])
  | some (.remove id) =>
    unless rows.contains id do throw s!"no row {id}"
    let gone := rows.toArray.filterMap fun (k, _) => if below rows k id then some k else none
    return (gone.foldl (fun m k => m.erase k) rows, #[], gone)
  | some (.text t) =>
    let some r := rows.get? t.row | throw s!"no row {t.row}"
    let edits ← Wire.toEdits t.edits
    let mut r := r
    for e in edits do
      match e with
      | .insert id after _ =>
        if r.known.contains id then continue
        if let some a := after then unless r.known.contains a do throw "an edit follows an unknown character"
        r := { r with edits := r.edits.push e, known := r.known.insert id }
      | .delete id =>
        unless r.known.contains id do throw "an edit deletes an unknown character"
        r := { r with edits := r.edits.push e }
    return (rows.insert t.row r.reparse, #[t.row], #[])
  | none => throw "a change has no kind"

/-- Apply a browser's changes, all or none. Returns the room, and whether anything changed. -/
def submit {σ : Type} {c : Auth.Current σ} (room : Room) (now : Nat) (s : Wire.Submit)
    (permission : Auth.Write c room.notebook) : Room := Id.run do
  let author := (permission.user, c.loginOf permission.user)
  let mut room := room
  if let some p := s.presence then
    room := { room with events := room.events.push { kind := some (.presence { p with site := s.site }) } }
  if s.changes.isEmpty then return room
  -- A browser types only under its own site number, so no two browsers make the same character id.
  let foreign := s.changes.any fun c => match c.kind with
    | some (.text t) => t.edits.any fun e => match e.kind with
      | some (.insert i) => (i.id.map (·.site)) != some s.site
      | _ => false
    | _ => false
  if foreign then
    return { room with events := room.events.push { kind := some (.problem { seq := s.seq, reason := "characters must use this browser's site" }) } }
  let result : Except String (Std.HashMap String LiveRow × Array String × Array String) :=
    s.changes.foldlM (init := (room.rows, #[], #[])) fun (rows, changed, gone) c => do
      let (rows, c', g') ← applyChange rows c
      return (rows, changed ++ c', gone ++ g')
  match result with
  | .error e =>
    return { room with events := room.events.push { kind := some (.problem { seq := s.seq, reason := e }) } }
  | .ok (rows, changed, gone) =>
    let mut events := room.events.push { kind := some (.applied { site := s.site, seq := s.seq, changes := s.changes }) }
    -- Rows whose parsed body changed are sent again, so browsers can show them.
    for id in changed.toList.eraseDups do
      if let (some before, some after) := (room.rows.get? id, rows.get? id) then
        if before.blocks != after.blocks then
          let blocks := match after.blocks with | .seq bs => bs.map Wire.ofValue | _ => #[]
          events := events.push { kind := some (.rendered { row := id, blocks }) }
      else if let some after := rows.get? id then
        let blocks := match after.blocks with | .seq bs => bs.map Wire.ofValue | _ => #[]
        events := events.push { kind := some (.rendered { row := id, blocks }) }
    let dirty := (changed ++ gone).foldl (·.insert ·) room.dirty
    let firstChange := if room.dirty.isEmpty then now else room.firstChange
    let next := { room with rows, events, dirty, lastChange := now, firstChange }
    -- Whoever edits is a member, and must agree to any sharing.
    let next := if next.members.any (·.1 == author.1) then next
      else
        let joined := { next with members := next.members.push author, metaDirty := true }
        { joined with events := joined.events.push (sharingEvent joined) }
    return contentChanged next

/-- Whether it is time to save: a pause of `idle` milliseconds, or `most` since the first unsaved change. -/
def due (room : Room) (now : Nat) (idle := 1000) (most := 5000) : Bool :=
  (room.metaDirty || !room.dirty.isEmpty) && (now - room.lastChange ≥ idle || now - room.firstChange ≥ most)

/-- Save the changed rows in one commit, based on the version the room last saved. -/
def save (room : Room) (author : String) : IO Room := do
  if room.dirty.isEmpty && !room.metaDirty then return room
  let scope := scopeOf room.notebook
  let moves : Array Move := room.dirty.toArray.qsort (· < ·) |>.map fun id =>
    match room.rows.get? id with
    | some r => ⟨scope, pointerOf id, some { value := encode r.row, layout := some (encode r.layout) }⟩
    | none => ⟨scope, pointerOf id, none⟩
  let moves := if !room.metaDirty then moves else moves ++ #[
    ⟨scope, "meta/members", some { value := encode room.members }⟩,
    ⟨scope, "meta/proposal", room.proposal.map fun p => { value := encode p }⟩,
    ⟨scope, "meta/published", some { value := encode room.published }⟩,
    ⟨scope, "meta/sources", some { value := encode (room.sources.toArray.qsort (·.1 < ·.1) |>.map (·.2)) }⟩]
  let tx : Transaction := { base := room.base, «message» := s!"Edit {room.notebook}", changes := #[], moves := some moves }
  match ← publish room.root author tx with
  | .ok id =>
    return { room with base := id, dirty := {}, metaDirty := false, events := room.events.push { kind := some (.saved { version := id }) } }
  | .error e =>
    -- Someone else changed the same rows. Keep the edits, and say so.
    return { room with events := room.events.push { kind := some (.problem { reason := s!"not saved: {repr e}" }) } }

inductive ShareAction where
  /-- Propose sharing a page: where it goes, its name, and the row it shows ("" for the whole notebook). -/
  | propose (space page root : String)
  | approve | decline
  /-- Take a page this notebook published off the site. Anyone who has edited the notebook may, since
  sharing needs everyone's agreement and they no longer agree. -/
  | unpublish (path : String)

/-- Whether a page name is allowed in a namespace. In the global namespace a page's name is the first part
of its address, so it must not be a user's or group's name, or a path of the site itself. -/
def checkPage {σ : Type} (c : Auth.Current σ) (space page : String) : Option String := Id.run do
  -- The global page `index` is the site's front page, at `/`.
  if space.isEmpty && page == "index" then return none
  unless Auth.validName page || (!page.isEmpty && !space.isEmpty && page.all fun c => c.isAlphanum || c == '-' || c == '_') do
    return some "Use a page name of lowercase letters, digits, hyphens and underscores."
  if space.isEmpty && (c.taken page || Auth.reservedNames.contains page) then
    return some s!"/{page} is a user's or group's namespace."
  return none

/-- Forget members who can no longer open the notebook, such as someone who left its group, so sharing does
not wait for them. If they come back and edit, they take part again. -/
def dropLeavers {σ : Type} (c : Auth.Current σ) (room : Room) : Room := Id.run do
  let mut kept := #[]
  for m in room.members do
    if c.mayOpen m.1 room.notebook then kept := kept.push m
  if kept.size == room.members.size then return room
  let p := room.proposal.map fun p => { p with approvals := p.approvals.filter fun a => kept.any (·.1 == a) }
  let room := { room with members := kept, proposal := p, metaDirty := true }
  return { room with events := room.events.push (sharingEvent room) }

/-- Act on sharing as someone who may edit the notebook. When every member has approved the same content,
the page is published, with the proposer's permission to publish there. Run it inside `Auth.reading`, so
that nobody's permissions change while it decides. -/
def share {σ : Type} {c : Auth.Current σ} (root : System.FilePath) (room : Room)
    (permission : Auth.Write c room.notebook) (action : ShareAction) : IO (Room × Option String) := do
  let user := (permission.user, c.loginOf permission.user)
  let mut room := dropLeavers c room
  match action, room.proposal with
  | .propose .., some _ => return (room, some "A proposal to share is already open.")
  | .propose space page row, none =>
    unless c.mayPublish user.1 space do
      return (room, some (if space.isEmpty then "Only administrators can publish to the global namespace."
        else s!"You cannot publish to /{space}."))
    if let some problem := checkPage c space page then return (room, some problem)
    unless row.isEmpty || room.rows.contains row do return (room, some "That row is gone.")
    -- Someone who proposes takes part, even before editing.
    unless room.members.any (·.1 == user.1) do room := { room with members := room.members.push user }
    let p : Proposal := ⟨user.1, "", #[user.1], space, page, row⟩
    room := { room with proposal := some { p with content := contentHash (proposed room p) }, metaDirty := true }
    room := { room with events := room.events.push (sharingEvent room s!"{user.2} proposed sharing this as /{(pathOf space page).dropEnd 5}.") }
  | .approve, none => return (room, some "Nothing has been proposed.")
  | .approve, some p =>
    unless room.members.any (·.1 == user.1) do return (room, some "Only people who have edited this notebook take part.")
    let content := contentHash (proposed room p)
    let p := if p.content == content then p else { p with content, approvals := #[] }
    let p := if p.approvals.contains user.1 then p else { p with approvals := p.approvals.push user.1 }
    room := { room with proposal := some p, metaDirty := true }
    room := { room with events := room.events.push (sharingEvent room s!"{user.2} approved.") }
  | .unpublish path, _ =>
    let path := if path.endsWith ".html" then path else path ++ ".html"
    -- Someone who edited the notebook may take down what it published; anyone else needs to be able to
    -- publish there.
    let member := room.members.any (·.1 == user.1) && room.published.contains path
    let result ← match c.publish? user.1 (spaceOf path) with
      | some p => unpublishPage root path p
      | none =>
        unless member do
          return (room, some "Only people who have edited this notebook, or who can publish there, can take it down.")
        move root user.1 (← Version.current root) path s!"Unpublish {path}" none
    match result with
    | .error e => return (room, some e)
    | .ok _ =>
      room := { room with published := room.published.erase path, metaDirty := true }
      room := { room with events := room.events.push (sharingEvent room s!"{user.2} took /{(path.dropEnd 5).toString} off the site.") }
      return (room, none)
  | .decline, none => return (room, some "Nothing has been proposed.")
  | .decline, some _ =>
    unless room.members.any (·.1 == user.1) do return (room, some "Only people who have edited this notebook take part.")
    room := { room with proposal := none, metaDirty := true }
    room := { room with events := room.events.push (sharingEvent room s!"{user.2} declined, so the notebook stays private.") }
  -- Everyone agrees: share it, if the proposer may still publish there.
  if let some p := room.proposal then
    if room.members.all (fun (id, _) => p.approvals.contains id) then
      let page := proposed room p
      let some permission := c.publish? p.proposer (spaceOf page.path)
        | return (room, some "The proposer can no longer publish there.")
      -- A page is only shared with its included files in it, as everyone saw them.
      if let some url := page.blocks.findSome? (fun | .include u => some u | _ => none) then
        return (room, some s!"{url} has not been fetched yet: {(room.failed.get? url).getD "try again in a moment."}")
      match ← publishPage root page permission with
      | .ok _ =>
        let published := if room.published.contains page.path then room.published else room.published.push page.path
        room := { room with proposal := none, published, metaDirty := true }
        room := { room with events := room.events.push (sharingEvent room "Everyone agreed, so it is now public." #[(page.path.dropEnd 5).toString]) }
      | .error e => return (room, some e)
  return (room, none)

end Pudding.Room
