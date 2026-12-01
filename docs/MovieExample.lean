import PuddingCore.CLI

namespace MovieExample
open Pudding Pudding.Form Lean

/-- Whether some text contains a non-whitespace character. Lean can check this with `decide`. -/
def hasText (text : String) : Bool := text.toList.any (!·.isWhitespace)

structure Title where
  text : String
  nonblank : hasText text = true

def Title.parse (raw : String) : Except String Title := do
  let text := raw.trimAscii.toString
  if h : hasText text = true then return ⟨text, h⟩
  else throw "Enter a nonblank title."

/-- Proofs are not stored, so decoding checks the text again. -/
instance : PuddingDB.Encode Title := ⟨fun t => .make (toString ``Title.mk) #[("text", .str t.text)]⟩
instance : PuddingDB.Decode Title := ⟨fun v => do
  let some fields := v.fields? (toString ``Title.mk) #["text"] | throw "expected a title"
  Title.parse (← PuddingDB.decode fields[0]!)⟩

inductive TitleSources where
  | both | catalog | newTitle
  deriving PuddingDB.Encode, PuddingDB.Decode

structure Movie where
  id : String
  title : Title
  sources : TitleSources
  collection : String := "screening"
  revision : Nat := 0
  deriving PuddingDB.Encode, PuddingDB.Decode

private def examples : Array Movie := #[
  ⟨"arrival", ⟨"Arrival", by decide⟩, .both, "screening", 0⟩,
  ⟨"alien", ⟨"Alien", by decide⟩, .catalog, "screening", 0⟩,
  ⟨"solaris", ⟨"Solaris", by decide⟩, .newTitle, "screening", 0⟩,
  ⟨"stalker", ⟨"Stalker", by decide⟩, .both, "archive", 0⟩]

private abbrev grants := [Plugins.Capability.readOwn, .writeOwn]

private def catalog (ctx : Plugins.Context grants) : Except String (Array Movie) := do
  let mut latest : Std.TreeMap String Movie := {}
  for movie in ← ctx.query Movie do
    if (latest.get? movie.id).all (·.revision < movie.revision) then
      latest := latest.insert movie.id movie
  return latest.values.toArray

private def movies (all : Array Movie) : Sources Movie :=
  .existing ((all.filter (·.collection == "screening")).map fun m => ⟨m.id, m.title.text, m⟩)

private def titles (knownTitles : Array Title) (all : Array Movie) (m : Movie) : Except String (Sources Title) := do
  let known := knownTitles ++ all.map (·.title)
  let mut options := #[]
  let mut seen : Std.HashSet String := {}
  for t in known do
    unless seen.contains t.text do
      options := options.push ⟨t.text, t.text, t⟩
      seen := seen.insert t.text
  return match m.sources with
    | .both => .either options Title.parse
    | .catalog => .existing options
    | .newTitle => .create Title.parse

structure Edit where
  movie : String
  revision : Nat
  title : Submission
  deriving FromJson

private def describe (all : Array Movie) (known : Array Title) (movie : Movie) : Except String Lean.Json := do
  return Lean.Json.mkObj [("movies", toJson (movies all).view), ("movie", toJson movie.id),
    ("revision", toJson movie.revision), ("currentTitle", toJson movie.title.text),
    ("title", toJson (← titles known all movie).view)]

def plugin : Plugins.Module grants where
  -- Queries match nested objects too, so each movie's title is already available.
  objects := examples.foldlM (fun db m => db.insert m) PuddingDB.Store.empty
  query ctx args := do
    let all ← catalog ctx
    let id := (args.getObjValAs? String "movie").toOption.getD "arrival"
    let m ← (movies all).accept ⟨.existing, id⟩
    describe all (← ctx.query Title) m
  action := some { run := fun ctx args => do
    let edit : Edit ← fromJson? args
    let all ← catalog ctx
    let m ← (movies all).accept ⟨.existing, edit.movie⟩
    unless m.revision == edit.revision do throw "This movie changed. Reload it before saving."
    let known ← ctx.query Title
    let next ← (← titles known all m).accept edit.title
    let updated := { m with title := next, revision := m.revision + 1 }
    let after := all.map fun old => if old.id == m.id then updated else old
    let view ← describe after (known.push next) updated
    return (view, #[← Plugins.addObject updated]) }

def registry := Plugins.Registry.empty.register "movies" [.readOwn, .writeOwn] plugin

end MovieExample
