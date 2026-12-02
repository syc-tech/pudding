import PuddingCore.Wire
open Pudding Pudding.Wire

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

@[instance_reducible] private def blockSchema : PuddingDB.HasSchema Block := by pudding_schema

private def bytes [Protobuf.ProtoMessage α] (msg : α) : IO ByteArray :=
  IO.ofExcept ((Protobuf.encode msg).mapError toString)

private def events : IO (Array Event) := do
  let blocks ← IO.ofExcept (Markdown.parseRow "Hello $x$ and [[proof]]\n\n```penrose\nSet A\n```")
  let row1 : Outline.Row := ⟨"", [1], none, #[]⟩
  let row2 : Outline.Row := ⟨"r1", [0, 1], some "proof", blocks⟩
  let text := Text.ofString "Hi"
  let welcome : Welcome := {
    site := 3, version := "abc"
    rows := #[{ place := some (ofPlace "r1" row1), text := ofEdits text },
      { place := some (ofPlace "r2" row2), blocks := blocks.map (ofValue ∘ PuddingDB.encode) }]
    blocks := some (ofSchema blockSchema.schema) }
  let typed := Text.typeAt text 3 0 "héllo ∑"
  return #[
    { kind := some (.welcome welcome) },
    { kind := some (.applied { site := 3, seq := 1, changes := #[{ kind := some (.text { row := "r1", edits := ofEdits typed }) }] }) },
    { kind := some (.rendered { row := "r2", blocks := #[ofValue (.int (-123456789012345678901234567890))] }) },
    { kind := some (.saved { version := "def" }) },
    { kind := some (.problem { seq := 4, reason := "changed" }) }]

/-- Values and edits come back exactly after a trip through their messages. -/
private def roundTrips : IO Unit := do
  for source in ["# Title\n\n- [x] *a* $b$\n- [[c]]", "| a | b |\n| - | - |\n| $x$ | [[y]] |", "```latex-macros\nx\n```"] do
    for b in ← IO.ofExcept (Markdown.parseRow source) do
      let v := PuddingDB.encode b
      let w ← IO.ofExcept (toValue (← IO.ofExcept ((Protobuf.decode (← bytes (ofValue v))).mapError toString)))
      check (v == w) s!"value round trip for {source}"
  check ((toValue { kind := some (.int "007") }).toOption.isNone) "whole numbers have one form"
  -- Edits of several people, typed and deleted in runs.
  let mut edits := Text.ofString "Shared"
  for (site, i, s) in [(1, 0, "ab"), (2, 3, "xyz"), (1, 1, "Q")] do
    edits := edits ++ Text.typeAt edits site i s
    edits := edits ++ Text.deleteAt edits 2 2
  check ((toEdits (ofEdits edits)).toOption == some edits) "edits round trip"
  check ((ofEdits (Text.ofString "Shared")).size == 1) "a run of typed text is one insert"

def main (args : List String) : IO Unit := do
  roundTrips
  let dir ← match args with
    | [d] => pure (System.FilePath.mk d)
    | _ => do
      let d := System.FilePath.mk ".lake" / "wire-check"
      IO.FS.createDirAll d
      pure d
  let sent ← events
  let mut out := ByteArray.empty
  for e in sent do out := out ++ (← IO.ofExcept (frame e))
  IO.FS.writeBinFile (dir / "lean.bin") out
  let node ← IO.Process.output { cmd := "node", args := #["tests/wire_check.mjs", dir.toString] }
  check (node.exitCode == 0) s!"protobuf.js disagrees: {node.stderr}{node.stdout}"
  IO.print node.stdout
  -- What protobuf.js wrote back is exactly what Lean sent.
  let back : Array Event ← IO.ofExcept (unframe (← IO.FS.readBinFile (dir / "js.bin")))
  check (back.size == sent.size) "every event came back"
  for (a, b) in sent.zip back do
    check ((← bytes a) == (← bytes b)) "an event changed on its way through protobuf.js"
  -- What protobuf.js sends is read as meant.
  let #[submit] := (← IO.ofExcept (unframe (← IO.FS.readBinFile (dir / "submit.bin"))) : Array Submit)
    | throw (IO.userError "expected one submission")
  check (submit.site == 3 && submit.seq == 9 && submit.changes.size == 3) "submission"
  let some (.add place) := submit.changes[0]!.kind | throw (IO.userError "add")
  check (place.id == "r3" && place.parent == "r1" && place.rank == #[2] && place.name == some "lemma") "place"
  let some (.text t) := submit.changes[1]!.kind | throw (IO.userError "text")
  let edits ← IO.ofExcept (toEdits t.edits)
  check (edits == [.insert ⟨40, 3⟩ none 'a', .insert ⟨41, 3⟩ (some ⟨40, 3⟩) '$', .insert ⟨42, 3⟩ (some ⟨41, 3⟩) 'b',
    .insert ⟨43, 3⟩ (some ⟨42, 3⟩) '$', .delete ⟨2, 0⟩]) s!"edits: {repr edits}"
  let some (.remove gone) := submit.changes[2]!.kind | throw (IO.userError "remove")
  check (gone == "r2") "remove"
  check ((submit.presence.map (·.user)) == some "ada") "presence"
  IO.println "wire tests passed"
