import PuddingCore.Room
open Pudding PuddingDB

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

/-- A simulated browser: its site, and the edits of each row as it has seen them. -/
structure Client where
  site : Nat
  seq : Nat := 0
  rows : Std.HashMap String (List Text.Edit) := {}
  pending : Array Wire.Change := #[]

def Client.text (c : Client) (row : String) : String := Text.text ((c.rows.get? row).getD [])

def Client.type (c : Client) (row : String) (index : Nat) (s : String) : Client :=
  let edits := (c.rows.get? row).getD []
  let new := Text.typeAt edits c.site index s
  { c with rows := c.rows.insert row (edits ++ new),
           pending := c.pending.push { kind := some (.text { row, edits := Wire.ofEdits new }) } }

def Client.delete (c : Client) (row : String) (index count : Nat) : Client :=
  let edits := (c.rows.get? row).getD []
  let new := Text.deleteAt edits index count
  { c with rows := c.rows.insert row (edits ++ new),
           pending := c.pending.push { kind := some (.text { row, edits := Wire.ofEdits new }) } }

def Client.add (c : Client) (id parent : String) (rank : List Nat) (name : Option String := none) : Client :=
  { c with rows := c.rows.insert id [],
           pending := c.pending.push { kind := some (.add { id, parent, rank := rank.toArray.map (·.toUInt64), name }) } }

def Client.flush (c : Client) : Client × Wire.Submit :=
  ({ c with seq := c.seq + 1, pending := #[] }, { site := c.site.toUInt64, seq := (c.seq + 1).toUInt64, changes := c.pending })

/-- Apply the events another browser's changes caused. -/
def Client.receive (c : Client) (events : Array Wire.Event) : IO Client := do
  let mut c := c
  for e in events do
    if let some (.applied a) := e.kind then
      if a.site.toNat == c.site then continue
      for ch in a.changes do
        match ch.kind with
        | some (.add p) => c := { c with rows := c.rows.insert p.id ((c.rows.get? p.id).getD []) }
        | some (.text t) =>
          let edits ← IO.ofExcept (Wire.toEdits t.edits)
          c := { c with rows := c.rows.insert t.row ((c.rows.get? t.row).getD [] ++ edits) }
        | _ => pure ()
  return c

def main : IO Unit := IO.FS.withTempDir fun root => do
  let mut room ← Room.load root "ideas"
  check room.rows.isEmpty "a new notebook is empty"
  let mut a : Client := { site := 1 }
  let mut b : Client := { site := 2 }
  -- A adds two rows; B sees them.
  a := (a.add "intro" "" [1]).add "proof" "intro" [1] (some "proof")
  a := a.type "intro" 0 "Claim: [[proof]]"
  let (a1, s) := a.flush; a := a1
  let start := room.events.size
  room := Room.submit room 0 s
  b ← b.receive (room.events.extract start room.events.size)
  check (b.text "intro" == "Claim: [[proof]]") "B sees A's row"
  -- Both type in the same row at once, then see each other's edits.
  a := a.type "intro" 0 "First "
  b := b.type "intro" 16 " by induction"
  b := b.delete "intro" 0 1
  let (a2, sa) := a.flush; a := a2
  let (b2, sb) := b.flush; b := b2
  let start := room.events.size
  room := Room.submit room 10 sa
  room := Room.submit room 20 sb
  let new := room.events.extract start room.events.size
  a ← a.receive new
  b ← b.receive new
  let live := (room.rows.get? "intro").get!.text
  check (a.text "intro" == live && b.text "intro" == live) s!"everyone agrees: {a.text "intro"} / {b.text "intro"} / {live}"
  check (live == "First laim: [[proof]] by induction") s!"both edits are kept: {live}"
  -- The row's parsed body was sent again as blocks.
  check (new.any fun e => match e.kind with | some (.rendered r) => r.row == "intro" | _ => false) "rendered"
  -- A move into its own child is refused, and nothing in that submission is applied.
  let bad : Wire.Submit := { site := 1, seq := 9, changes := #[
    { kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt [] 1 0 "lost") }) },
    { kind := some (.move { id := "intro", parent := "proof", rank := #[1] }) }] }
  room := Room.submit room 30 bad
  check (match room.events.back?.bind (·.kind) with | some (.problem p) => p.seq == 9 | _ => false) "a cycle is refused"
  check ((room.rows.get? "proof").get!.text == "") "and nothing of it is applied"
  -- The composed notebook puts the child where its name is.
  room := Room.submit room 40 { site := 1, seq := 10, changes := #[
    { kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt [] 1 0 "Easy.") }) }] }
  check (Room.compose room "intro" == #[.paragraph #[.text "First laim: ", .text "Easy.", .text " by induction"]])
    s!"composed: {Lean.toJson (Room.compose room "intro")}"
  -- Saving waits for a pause, then commits every changed row at once.
  check (!Room.due room 500 && Room.due room 1500) "saved after a pause"
  room ← Room.save room "editor"
  check room.dirty.isEmpty "saved"
  check (match room.events.back?.bind (·.kind) with | some (.saved _) => true | _ => false) "browsers hear it was saved"
  -- Opening the notebook again gives the same rows and text.
  let again ← Room.load root "ideas"
  check ((again.rows.get? "intro").map (·.text) == some live) "reloaded text"
  check ((again.rows.get? "proof").map (·.name) == some (some "proof")) "reloaded place"
  -- Removing a row removes the rows below it.
  room := Room.submit room 50 { site := 1, seq := 11, changes := #[{ kind := some (.remove "intro") }] }
  check room.rows.isEmpty "removed with its children"
  room ← Room.save room "editor"
  check (← Room.load root "ideas").rows.isEmpty "removed in the database too"
  IO.println "room tests passed"
