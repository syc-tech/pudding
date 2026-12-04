import PuddingCore
import PuddingCore.Server
import PuddingDB.Correctness
import PuddingDB.Datalog
import Std.Http.Test.Helpers

open PuddingDB Lean

private structure First where
  labels : Array String
  deriving Encode, Decode, BEq

private structure Second where
  labels : Array String
  deriving Encode, Decode, BEq

private abbrev FirstAlias := First

private structure Pair where
  left : First
  right : First
  deriving Encode, Decode, BEq

-- Ambiguous argument names must be rejected at compile time.
private inductive Repeated where
  | mk (a : Nat) (a : Nat)
#check_failure schemaOf Repeated
private inductive Clash where
  | mk : Nat → («0» : Nat) → Clash
#check_failure schemaOf Clash

private structure AtSign where
  «@» : String
  deriving Encode, Decode, BEq

private structure Mismatched where
  text : String
private instance : Encode Mismatched := ⟨fun x => .str x.text⟩
private instance : Decode Mismatched := ⟨fun | .str s => .ok ⟨s⟩ | _ => .error "expected a string"⟩

/-- Commit an edited snapshot as the site's owner, as the command line does. -/
def publishAsOwner (w : Pudding.Workspace) (dir : System.FilePath) (next : PuddingDB.Store) (message : String) :
    IO (Except String String) :=
  Pudding.Auth.reading dir fun _ c =>
    w.publish dir next (Pudding.Auth.Writer.owner (c := c) (Pudding.Auth.Owner.commandLine "test")) message

/-- Structure and encoding agree here, but decoding changes the value. -/
private structure Lossy where
  text : String
  deriving Encode
private instance : Decode Lossy := ⟨fun _ => .ok ⟨"other"⟩⟩

private structure Checked where
  text : String
  nonempty : text.isEmpty = false
private instance : Encode Checked := ⟨fun x => .make (toString ``Checked.mk) #[("text", .str x.text)]⟩
private instance : Decode Checked := ⟨fun v => do
  let some fields := v.fields? (toString ``Checked.mk) #["text"] | throw "expected Checked"
  let text : String ← decode fields[0]!
  if h : text.isEmpty = false then return ⟨text, h⟩ else throw "empty text"⟩

private structure Broken where
  text : String
  deriving Encode
private instance : Decode Broken := ⟨fun _ => .error "broken decoder"⟩

private abbrev RuleText := String × Array Json × Array (String × Array Json)

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

private def lookup [Decode α] [HasSchema α] (db : Store) : Except String (Array α) :=
  db.query α

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "test.pudding"
  let item : First := ⟨#["shared", "shared"]⟩
  let db ← IO.ofExcept (Store.empty.insert item)
  check (db.nodeCount == 2) "expected one sequence and one constructor node"
  check ((← IO.ofExcept (db.insert item)).nodeCount == 2) "equal objects should reuse all nodes"
  let db ← IO.ofExcept (db.insert (Second.mk item.labels))
  check (db.nodeCount == 3) "different constructors should share their arguments"
  let db ← IO.ofExcept (db.insert (Pair.mk item item))
  check (db.nodeCount == 4) "repeated nested objects should be stored once"
  let before := db.nodeCount
  let db ← IO.ofExcept (do (← db.insert (#[] : Array Nat)).insert (#[] : Array Bool))
  check (db.nodeCount == before + 1) "one empty array"
  let db ← IO.ofExcept (do (← db.insert (#[true] : Array Bool)).insert (#[7] : Array Nat))
  db.save path
  let text ← IO.FS.readFile path
  check (!text.contains "Nat" && !text.contains "Array" && !text.contains "String") "no types on disk"
  let db ← Store.load path
  check ((← IO.ofExcept (db.query FirstAlias)) == #[item]) "alias lookup, nested matches and deduplication"
  check ((← IO.ofExcept (db.query Second)) == #[⟨item.labels⟩]) "different constructors"
  check ((← IO.ofExcept (db.query (Array Nat))) == #[#[], #[7]]) "the empty array matches Array Nat"
  check ((← IO.ofExcept (db.query (Array Bool))) == #[#[], #[true]]) "the empty array matches Array Bool"
  check ((← IO.ofExcept (db.query (Array String))) == #[item.labels, #[]]) "nested arrays match"
  check ((← IO.ofExcept (db.query String)) == #["shared"]) "nested literals match once"
  check ((← IO.ofExcept (db.query First "elsewhere")).isEmpty) "scope isolation"
  let results ← IO.ofExcept (@lookup First _ (by pudding_schema) db)
  check (results == #[item]) "generic lookup"
  let erased := db.eraseValue "main" (encode item)
  check ((← IO.ofExcept (erased.query First)) == #[item]) "still reachable through the pair"
  let erased := erased.eraseValue "main" (encode (Pair.mk item item))
  check ((← IO.ofExcept (erased.query First)).isEmpty) "unreachable objects do not match"
  erased.save path
  check ((← Store.load path).nodeCount < db.nodeCount) "saving drops unreachable nodes"
  let next ← IO.ofExcept (db.insert (First.mk #["shared", "next"]))
  check (next.nodeCount == db.nodeCount + 2) "partial structural sharing"
  next.save path
  check ((← IO.ofExcept ((← Store.load path).query First)).size == 2) "snapshot replacement"
  let sample := "PUDDING-DB 3\nT [0,null,\"First.mk\"]\nT [0,\"name\",\"example\"]\n" ++
    "T [1,null,\"Pair.mk\"]\nT [1,\"left\",[0]]\nT [1,\"right\",[0]]\nT [2,null,[]]\nT [2,0,[1]]\n" ++
    "R [\"main\",[2]]\nEND 7 1\n"
  IO.FS.writeFile path sample
  let loaded ← Store.load path
  check (loaded.nodeCount == 3 && (loaded.roots "main").size == 1) "load the documented format"
  loaded.save path
  check ((← IO.FS.readFile path) == sample) "save the documented format"
  for (bad, reason) in [("", "trailer"), ("T [0,null]\nEND 1 0\n", "expected a triple"),
      ("T [0,null,5]\nEND 1 0\n", "invalid constructor head"),
      ("T [0,\"x\",1]\nEND 1 0\n", "argument before constructor"),
      ("T [0,null,\"A\"]\nT [0,\"x\",[0]]\nEND 2 0\n", "invalid node reference"),
      ("T [0,null,\"A\"]\nT [1,null,\"A\"]\nEND 2 0\n", "duplicate node"),
      ("T [0,null,\"A\"]\nT [0,\"y\",1]\nT [0,\"x\",1]\nEND 3 0\n", "unordered"),
      ("T [0,null,\"A\"]\nT [0,\"x\",1]\nT [0,\"x\",2]\nEND 3 0\n", "duplicate arguments"),
      ("T [0,null,\"A\"]\nT [0,0,1]\nEND 2 0\n", "expected a named argument"),
      ("T [0,null,[]]\nT [0,1,5]\nEND 2 0\n", "sequence positions"),
      ("T [0,null,[]]\nT [0,\"0\",5]\nEND 2 0\n", "sequence positions"),
      ("T [1,null,\"A\"]\nEND 1 0\n", "unexpected subject"),
      ("R [\"main\",[0]]\nEND 0 1\n", "invalid root reference"),
      ("R [\"main\",1]\nR [\"main\",1]\nEND 0 2\n", "duplicate root"),
      ("R [\"main\",1]\nT [0,null,\"A\"]\nEND 1 1\n", "triple after roots"),
      ("T [0,null,\"A\"]\nEND 2 0\n", "trailer"), ("oops\nEND 0 0\n", "unknown record")] do
    IO.FS.writeFile path ("PUDDING-DB 3\n" ++ bad)
    let message ← try
      discard <| Store.load path
      pure "accepted"
    catch e => pure (toString e)
    check (message.contains reason) s!"invalid file, expected {reason}: {message}"
  for version in [1, 2] do
    let older := s!"PUDDING-DB {version}\nEND 0 0\n"
    IO.FS.writeFile path older
    let message ← try
      discard <| Store.load path
      pure "accepted"
    catch e => pure (toString e)
    check (message.contains "older format") "explain how to handle older files"
    check ((← IO.FS.readFile path) == older) "leave older files unchanged"
  -- Names that look like syntax, and values with similar triples, must all stay distinct.
  let tricky := #[encode (AtSign.mk "hello"), .seq #[.int 5], .ctor "[]" #[("0", .int 5)], .ctor "[]" #[],
    .seq #[], .ctor "" #[("", .str "")], .ctor "@" #[("@", .str "@")], .str "[]", .str "", .int 0, .str "0",
    .int (-7), .int (10 ^ 40), .ctor "Bool.true" #[], .str "a\n\"b\\", .seq #[.seq #[]]]
  let saved ← IO.ofExcept (tricky.foldlM (fun s v => s.insertValue "main" v) Store.empty)
  saved.save path
  check ((← Store.load path).roots "main" == tricky) "tricky values survive saving"
  check ((← IO.ofExcept ((← Store.load path).query AtSign)) == #[⟨"hello"⟩]) "field named @"
  for v in tricky do
    check ((Json.parse (toJson v).compress >>= Value.fromJson?).toOption == some v) s!"wire round trip: {repr v}"
  let ab := #[("a", Value.int 1), ("b", .int 2)]
  check (Value.make "P" ab.reverse == .ctor "P" ab) "make sorts arguments"
  for bad in [Value.ctor "P" ab.reverse, .make "P" #[("a", .int 1), ("a", .int 2)],
      .seq #[.ctor "Q" #[("x", .ctor "P" ab.reverse)]]] do
    check (!(Store.empty.insertValue "main" bad).isOk) "invalid values are rejected, never changed"
    check (Repo.invalid? [{ scope := "main", add := #[bad] }] []).isSome "commits reject invalid values"
  check (!(Store.empty.insert (Mismatched.mk "hi")).isOk) "an encoder must match its type"
  check (!(Store.empty.insert (Lossy.mk "hi")).isOk) "decoding must preserve the value"
  let good : Checked := ⟨"good", by decide⟩
  let refined ← IO.ofExcept (do
    (← Store.empty.insert good).insertValue "main" (.make (toString ``Checked.mk) #[("text", .str "")]))
  check ((← IO.ofExcept (refined.query Checked)).map (·.text) == #["good"]) "objects that fail a proof do not belong to the type"
  check ((schemaOf Checked).refined && !(schemaOf First).refined) "track proof fields"
  check (!(Query.plan "select * from T" (Json.mkObj []) [("T", schemaOf Checked)]).isOk) "SQL rejects proof fields"
  let x : Fixpoint.Term := .var 0
  let rules : List Fixpoint.Rule := [⟨⟨1, [x]⟩, [⟨0, [x]⟩]⟩, ⟨⟨2, [x]⟩, [⟨1, [x]⟩]⟩]
  let one : Fixpoint.Fact := ⟨0, [5]⟩
  let source : Fixpoint.Source := {
    holds := fun f => decide (f = one)
    lookup := fun _ _ => [one]
    complete := by intro f known h _; simp at h; simp [h] }
  let (exact, steps) ← IO.ofExcept (Fixpoint.solve rules source)
  check (exact.val.size == 2 && exact.val.contains ⟨2, [5]⟩ && !exact.val.contains one)
    "the solver keeps derived facts, and never copies stored ones"
  for limit in [0:steps] do
    check (!(Fixpoint.solve rules source (some limit)).isOk) "every lower limit is an error, never a partial answer"
  check (Fixpoint.solve rules source (some steps)).isOk "the limit includes its last step"
  -- Datalog programs that use objects, direct edges and nested paths.
  let person := fun (name : String) (boss : Option Value) => Value.make "Person" <|
    #[("name", .str name), ("boss", encode boss)]
  let ann := person "Ann" none
  let bob := person "Bob" (some ann)
  let cat := person "Cat" (some bob)
  let people : Schema := { shapes := #[.sum #[("Person", #[("boss", 2), ("name", 1)])], .str, .any] }
  let view := View.ofValues #[cat, .make "Other" #[("name", .str "Ann")]]
  check (view.select people == #[ann, bob, cat]) "a view includes nested objects once"
  let run := fun (sources : Array (String × Array String)) (rules : Array RuleText) (output : String) (mode : Query.Mode) => do
    let program : Datalog.Program := ⟨sources.map fun (r, fields) => ⟨r, "Person", fields⟩,
      rules.map fun (head, terms, body) => ⟨⟨head, terms⟩, body.map fun (r, ts) => ⟨r, ts⟩⟩, output⟩
    Datalog.run program [("Person", people)] view mode
  let rows := fun (sources : Array (String × Array String)) (rules : Array RuleText) (output : String) => do
    let result ← IO.ofExcept (← run sources rules output .execute)
    let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "rows")
    return (rows.map Json.compress).qsort (· < ·)
  let expect := fun (values : Array Value) => (values.map fun v => (toJson #[v]).compress).qsort (· < ·)
  check ((← rows #[("person", #["."])] #[] "person") == expect #[ann, bob, cat]) "whole objects"
  check ((← rows #[("person", #[".name"])] #[] "person") == expect #[.str "Ann", .str "Bob", .str "Cat"]) "output a source"
  check ((← rows #[] #[("out", #["$p"], #[(".name", #["$p", "Ann"])])] "out") ==
    expect #[ann, .make "Other" #[("name", .str "Ann")]]) "a direct edge lookup works for any type"
  check ((← rows #[("person", #["."])] #[("out", #["$p"], #[("person", #["$p"]), (".name", #["$p", "Ann"])])] "out") ==
    expect #[ann]) "combine a type and an edge"
  check ((← rows #[] #[("out", #["$n"], #[(".boss.val.name", #[toJson cat, "$n"])])] "out") ==
    expect #[.str "Bob"]) "objects as constants, with a nested path"
  check ((← rows #[] #[("above", #["$p", "$b"], #[(".boss.val", #["$p", "$b"])]),
      ("above", #["$p", "$c"], #[("above", #["$p", "$b"]), (".boss.val", #["$b", "$c"])]),
      ("out", #["$n"], #[("above", #[toJson cat, "$b"]), (".name", #["$b", "$n"])])] "out") ==
    expect #[.str "Ann", .str "Bob"]) "recursion over direct lookups"
  check ((← rows #[] #[("out", #["new"], #[])] "out") == expect #[.str "new"]) "a constant that is not stored"
  check ((← rows #[] #[("out", #["$x"], #[(".name", #["$x", "$x"])])] "out").isEmpty) "repeated variables"
  check ((← rows #[] #[] ".name").size == 4) "output an edge"
  let invalid : List (Array (String × Array String) × Array RuleText × String) := [(#[("p", #[".missing"])], #[], "p"), (#[("p", #[".boss.val"])], #[], "p"),
      (#[("p", #[".", "."])], #[], "p"), (#[(".p", #["."])], #[], ".p"), (#[], #[], "missing"),
      (#[], #[(".out", #["$x"], #[(".name", #["$x", "$y"])])], ".out"),
      (#[], #[("out", #["$x"], #[(".name", #["$x"])])], "out"), (#[], #[("out", #["$x"], #[(". name", #["$x", "$y"])])], "out"),
      (#[], #[("out", #["$z"], #[(".name", #["$x", "$y"])])], "out")]
  for (sources, rules, output) in invalid do
    check (!(← run sources rules output .execute).isOk && !(← run sources rules output .explain).isOk)
      s!"invalid program: {output}"
  let plan ← IO.ofExcept (← run #[("person", #[".name"])] #[("out", #["$n"], #[("person", #["$n"])])] "out" .explain)
  check (plan.compress.contains "find ($_1, .name, $n)" && plan.compress.contains "$_1 is Person") s!"explain shows the lookups: {plan.compress}"
  let broken ← IO.ofExcept (Store.empty.insertValue "main" (encode (Broken.mk "x")))
  check (!(broken.query Broken).isOk) "a broken decoder is still an error"
  let flags ← IO.ofExcept (Store.empty.insertValue "main" (.make "Flag.mk" #[("on", encode true), ("tag", .str "$x")]))
  let flag : Schema := { shapes := #[.sum #[("Flag.mk", #[("on", 1), ("tag", 1)])], .any] }
  let flagView := View.ofValues (flags.roots "main")
  for (on, tag, expected) in [(Json.bool true, "$$x", 1), (Json.mkObj [("Bool.true", Json.mkObj [])], "$$x", 1),
      (Json.bool false, "$$x", 0), (Json.bool true, "$$y", 0), (Json.bool true, "$any", 1)] do
    let program : Datalog.Program := ⟨#[⟨"flag", "Flag", #[".on", ".tag"]⟩],
      #[⟨⟨"out", #[toJson "yes"]⟩, #[⟨"flag", #[on, toJson tag]⟩]⟩], "out"⟩
    let result ← IO.ofExcept (← Datalog.run program [("Flag", flag)] flagView .execute)
    let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "rows")
    check (rows.size == expected) s!"Datalog constants: {on.compress} {tag}"
  IO.FS.withTempDir fun site => do
    let current := History.Version.current site
    let publish := fun (base : String) (changes : Array History.Change) (moves : Array Repo.Move) => do
      let tx : History.Transaction := { base, message := "m", changes, moves := some moves }
      History.publish site "test" tx
    let commit := fun base changes moves => do
      match ← publish base changes moves with
      | .ok id => return id
      | .error e => throw (IO.userError s!"publish: {repr e}")
    let conflicts := fun base changes moves => do
      return match ← publish base changes moves with
        | .error (.conflict _ scopes) => scopes
        | _ => #[]
    let one : Repo.Target := ⟨.int 1, some (.str "-- one")⟩
    let two : Repo.Target := ⟨.int 2, none⟩
    check ((← current).id == History.emptyId) "a new database starts with the empty version"
    check ((← commit History.emptyId #[] #[]) == History.emptyId) "an empty commit changes nothing"
    check (!(← (History.currentPath site).pathExists)) "an empty commit creates no files"
    let a ← commit History.emptyId #[{ scope := "main", add := #[.int 1, .int 2] }] #[⟨"main", "p", some one⟩]
    let b ← commit a #[{ scope := "main", add := #[.int 3], remove := #[.int 1] }] #[⟨"main", "p", some two⟩]
    check ((← conflicts a #[{ scope := "main", add := #[.int 4], remove := #[.int 1] }] #[]) == #["main"]) "competing replacements conflict"
    check ((← commit a #[{ scope := "main", add := #[.int 3], remove := #[.int 1] }] #[⟨"main", "p", some two⟩]) == b)
      "edits with the same result agree"
    check ((← commit a #[{ scope := "main", add := #[.int 1] }] #[]) == b)
      "adding what the base already had does not bring it back"
    check ((← commit a #[{ scope := "main", remove := #[.int 3] }] #[]) == b)
      "removing what the base never had does not remove it"
    check ((← conflicts a #[{ scope := "main", add := #[.int 9] }] #[⟨"main", "p", some ⟨.int 7, none⟩⟩]) == #["main"])
      "competing pointer moves conflict"
    check ((← conflicts a #[] #[⟨"main", "p", none⟩]) == #["main"]) "deleting a moved pointer conflicts"
    check ((← conflicts a #[] #[⟨"main", "p", some ⟨.int 2, some (.str "layout")⟩⟩]) == #["main"]) "layouts conflict too"
    check ((← commit a #[] #[⟨"main", "p", some one⟩]) == b) "a move back to the base's target is not an edit"
    check (!(← (← current).state).contains "main" (.int 9)) "a conflict rejects the whole transaction"
    let c ← commit a #[{ scope := "main", add := #[.int 5] }] #[⟨"other", "p", some one⟩]
    let version ← current
    check (version.id == c && (← version.parents) == some (b, a)) "record the previous commit and the base"
    check (((← version.state).roots "main").qsort (fun x y => (toJson x).compress < (toJson y).compress) ==
      #[.int 2, .int 3, .int 5]) "additions merge"
    check ((← version.pointer? "main" "p") == some two && (← version.pointer? "other" "p") == some one) "pointer scopes"
    let some first ← version.find? a | throw (IO.userError "missing version")
    check ((← first.pointer? "main" "p") == some one && (← first.parents) == some (History.emptyId, History.emptyId)) "old pointers"
    let some empty ← version.find? History.emptyId | throw (IO.userError "missing empty version")
    check (← empty.state).isEmpty "the empty version can always be read"
    for bad in ["", "x", "../store", String.ofList (List.replicate 64 'a')] do
      check (← version.find? bad).isNone "unknown commit IDs"
      check ((← publish bad #[] #[]) matches .error .unknownBase) "unknown bases"
    for moves in [#[⟨"main", "q", some one⟩, ⟨"main", "q", none⟩], #[⟨"", "q", some one⟩],
        #[⟨"main", "q", some ⟨.ctor "P" #[("b", .int 1), ("a", .int 1)], none⟩⟩]] do
      check ((← publish c #[] moves) matches .error (.invalid _)) "invalid moves"
  -- These are real version 3 files, written by the code that used that format.
  let files := fun (folder : System.FilePath) => do
    let names := (← (folder / "history").readDir).map (·.path)
    (names.push (folder / "current.pudding")).mapM fun path => do return (path.fileName, ← IO.FS.readFile path)
  let install := fun (site : System.FilePath) => do
    IO.FS.createDirAll (site / ".pudding" / "history")
    for (name, text) in ← files "tests/fixtures/v3" do
      let name := name.getD ""
      let folder := if name == "current.pudding" then site / ".pudding" else site / ".pudding" / "history"
      IO.FS.writeFile (folder / name) text
  let fails := fun (act : IO Unit) => do
    try
      act
      pure false
    catch _ => pure true
  IO.FS.withTempDir fun site => do
    install site
    let before ← files (site / ".pudding")
    check (← fails (discard (History.Version.current site))) "never treat an older database as empty"
    check (← fails (discard (History.publish site "x" { base := History.emptyId, message := "", changes := #[] })))
      "never write beside an older database"
    let old ← Legacy.versions site
    check (old.size == 5 && (← History.migrate site) == 5) "convert every commit"
    check ((← files (site / ".pudding")) == before) "conversion leaves the old files unchanged"
    let mut version ← History.Version.current site
    for (r, expected) in old.reverse do
      check (History.diff expected (← version.state)).isEmpty "converted state"
      check (version.commit.any fun c => c.author == r.author && c.message == r.message) "converted details"
      let some (previous, _) ← version.parents | throw (IO.userError "missing parents")
      let some next ← version.find? previous | throw (IO.userError "missing version")
      version := next
    check (version.id == History.emptyId) "the converted history has no extra versions"
    let saved ← IO.FS.readBinFile (History.currentPath site)
    check (← fails (discard (History.migrate site))) "never convert over a database"
    check ((← IO.FS.readBinFile (History.currentPath site)) == saved) "a refused conversion changes nothing"
    let head ← History.Version.current site
    check (← History.publish site "x" { base := head.id, message := "", changes := #[{ scope := "new", add := #[.int 1] }] }).isOk
      "commit after converting"
  IO.FS.withTempDir fun site => do
    install site
    for entry in ← (site / ".pudding" / "history").readDir do
      let text ← IO.FS.readFile entry.path
      IO.FS.writeFile entry.path (text.replace "step 1" "step X")
    check (← fails (discard (History.migrate site))) "refuse to convert damaged history"
    check (!(← (History.currentPath site).pathExists)) "a failed conversion creates no database"
  IO.FS.withTempDir fun site => do
    IO.FS.createDir (site / ".pudding")
    IO.FS.writeFile (site / ".pudding" / "history.pudding") "PUDDING-DB 3\nEND 0 0\n"
    check (← fails (discard (History.Version.current site))) "never ignore an older history file"
  IO.FS.createDir (dir / "guides")
  IO.FS.writeFile (dir / "guides" / "start.md") "Hello\n"
  let pages ← IO.ofExcept ((← Pudding.importDocs dir).query Pudding.Page publicScope)
  check (pages == #[⟨"guides/start.html", "guides/start.md", #[.paragraph #[.text "Hello"]]⟩]) "Markdown import"
  let tpl := dir / "index.md.tpl"
  IO.FS.writeFile tpl "# {{ site.title }}\n\n[**Guide**](guides/start.html)"
  IO.FS.writeFile (dir / "site.yml") "title: 'Example: A & B' # site name"
  let assets := dir / "static" / "assets"
  IO.FS.createDirAll assets
  let bytes := ByteArray.mk #[0, 127, 255]
  IO.FS.writeBinFile (assets / "sample.bin") bytes
  Pudding.importSite dir (Pudding.Auth.Owner.commandLine "local:import")
  check ((← Pudding.buildSite dir) == 2) "first site build"
  let html ← IO.FS.readFile (dir / "dist" / "index.html")
  check (html.contains "<title>Example: A &amp; B</title>") "quoted YAML and escaped title"
  check (html.contains "<a href=\"guides/start.html\"><strong>Guide</strong></a>") "Markdown rendering"
  check ((← IO.FS.readBinFile (dir / "dist" / "assets" / "sample.bin")) == bytes) "binary asset copy"
  IO.FS.writeFile tpl "# {{ site.missing }}"
  let failed ← try
    Pudding.importSite dir (Pudding.Auth.Owner.commandLine "local:import")
    pure false
  catch _ => pure true
  check failed "undefined template variable"
  check ((← IO.FS.readFile (dir / "dist" / "index.html")) == html) "preserve last successful build"
  IO.FS.removeFile tpl
  IO.FS.removeFile (assets / "sample.bin")
  Pudding.importSite dir (Pudding.Auth.Owner.commandLine "local:import")
  check ((← Pudding.buildSite dir) == 1) "rebuild after removal"
  check (!(← (dir / "dist" / "index.html").pathExists)) "prune deleted page"
  check (!(← (dir / "dist" / "assets" / "sample.bin").pathExists)) "prune deleted asset"
  let w ← Pudding.checkout dir
  let snapshot := w.stored
  check ((← IO.ofExcept (snapshot.query Pudding.Page publicScope)) == #[{ pages[0]! with title := "Example: A & B" }]) "rebuilt site snapshot"
  let native : Pudding.Page := ⟨"native.html", "From Lean", #[.heading 1 #[.text "From Lean"],
    .paragraph #[.text "A & B ", .code "a`b"], .code "lean" "#check Nat\n"]⟩
  discard <| IO.ofExcept (← publishAsOwner w dir (← IO.ofExcept (do (← snapshot.insert native publicScope).insert item)) "Add native page")
  IO.FS.removeFile (dir / "guides" / "start.md")
  IO.FS.removeFile (dir / "site.yml")
  check ((← Pudding.buildSite dir) == 2) "render saved pages without sources"
  let nativeHtml ← IO.FS.readFile (dir / "dist" / "native.html")
  check (nativeHtml == Pudding.toHtml native) "render native content"
  let response ← Pudding.readResponse dir
  IO.FS.writeFile (assets / "notes.txt") "served asset"
  let handler := Pudding.Web.handler dir (Pudding.readResponse dir)
  for (url, status, payload) in [("/native.html", "200", "<title>From Lean</title>"),
      ("/api/site", "200", "native.html"), ("/assets/notes.txt", "200", "served asset"),
      ("/missing", "404", "Not found")] do
    let request := s!"GET {url} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
    Std.Http.Internal.Test.checkTimed url 3000 request handler.onRequest fun raw => do
      let response := String.fromUTF8! raw
      check (response.startsWith ("HTTP/1.1 " ++ status) && response.contains payload) s!"HTTP {url}"
  let wire := (toJson response).compress
  let decoded : Pudding.API.SiteResponse ← IO.ofExcept (Json.parse wire >>= fromJson?)
  check (response == decoded) "public JSON round trip"
  IO.FS.withTempDir fun uiRoot => do
    check ((← Pudding.UI.publish uiRoot decoded) == 2) "publish from response alone"
    check ((← IO.FS.readFile (uiRoot / "dist" / "native.html")) == nativeHtml) "same HTML from JSON"
    check (!(← (uiRoot / ".pudding").pathExists)) "standalone UI should not create a database"
    let bad := { decoded with pages := #[{ route := "../escape.html", title := "", blocks := #[] }] }
    let rejected ← try
      discard <| Pudding.UI.publish uiRoot bad
      pure false
    catch _ => pure true
    check rejected "reject invalid response route"
    check ((← IO.FS.readFile (uiRoot / "dist" / "native.html")) == nativeHtml) "preserve published site"
  let exportDir := dir / ".export"
  check ((← Pudding.exportSite dir exportDir) == 2) "export saved pages"
  let imported ← Pudding.importDocs exportDir
  let exportedPages ← IO.ofExcept (imported.query Pudding.Page publicScope)
  check (exportedPages.any (fun p => Pudding.toHtml p == nativeHtml)) "export and reimport native page"
  Pudding.importSite dir (Pudding.Auth.Owner.commandLine "local:import")
  let refreshed := (← Pudding.checkout dir).stored
  check ((← IO.ofExcept (refreshed.query First)) == #[item]) "preserve unrelated roots on import"
  check ((← IO.ofExcept (refreshed.query Pudding.Page publicScope)) == #[native]) "preserve native pages on import"
  -- The site's pages are pointers named by their addresses, so a snapshot with two pages at one address is
  -- refused, and pages an older version kept as public members become pointers on the next commit.
  let w ← Pudding.checkout dir
  check ((← Pudding.Site.pages (← History.Version.current dir)).map (·.path) == #["native.html"]) "pages are pointers"
  let twin : Pudding.Page := { native with title := "Twin" }
  let twice ← IO.ofExcept (w.stored.insert twin publicScope)
  check ((← publishAsOwner w dir twice "Two at one address") matches .error _) "two pages at one address"
  let old : Pudding.Page := ⟨"old.html", "Old", #[]⟩
  let head ← History.Version.current dir
  check ((← History.publish dir "test"
    { base := head.id, message := "An older page", changes := #[⟨publicScope, #[encode old], #[]⟩] }) matches .ok _) "an older page"
  let w ← Pudding.checkout dir
  check ((← IO.ofExcept (w.stored.query Pudding.Page publicScope)).size == 2) "an older page is seen"
  discard <| IO.ofExcept (← publishAsOwner w dir w.stored "Unchanged")
  let head ← History.Version.current dir
  check (((← Pudding.Site.pages head).map (·.path)).qsort (· < ·) == #["native.html", "old.html"]) "it became a pointer"
  check (!((← head.state).roots publicScope).contains (encode old)) "and is no longer a member"
  for source in #["# Heading\n\n> A **bold** _quote_.",
      "- one\n  - nested\n- two", "4. four\n5. five", "- [x] done\n- [ ] pending",
      "| X | Y |\n|---|---|\n| [Link](x) | `code` |",
      "A  \nB\nC\n\n~~~lean\n```\n~~~", "![alt](photo.jpg \"Title\")"] do
    let page ← IO.ofExcept (Pudding.Markdown.importPage "test.md" source "test")
    let md := Pudding.Markdown.exportPage page
    let again ← IO.ofExcept (Pudding.Markdown.importPage "test.md" md "test")
    check (Pudding.toHtml again == Pudding.toHtml page) s!"Markdown round trip: {md}"
  for (source, fragment) in [("# Q&amp;A", "<title>Q&amp;A</title>"),
      ("[x](http://e.com/?a=1&amp;b=2)", "href=\"http://e.com/?a=1&amp;b=2\""),
      ("![&copy; &#x41;](a.png)", "alt=\"© A\""), ("&ngE; &#0;", "<p>≧̸ \uFFFD</p>"),
      ("[x](a.html \"R&amp;D\")", "title=\"R&amp;D\""),
      ("Total\n\\===", "<p>Total\n===</p>"), ("[x](</?a=1\\&copy;>)", "href=\"/?a=1&amp;copy;\""),
      ("[x](javascript:alert%281%29)", "<p>x</p>"), ("[x](JAVA&#10;SCRIPT&#58;alert)", "<p>x</p>"),
      ("![pic](data:text/html,x)", "<p>pic</p>"), ("[x](mailto:a@example.org)", "href=\"mailto:"),
      ("[x](guide.html?t=1:2)", "href=\"guide.html?t=1:2\"")] do
    let page ← IO.ofExcept (Pudding.Markdown.importPage "test.md" source "test")
    let html := Pudding.toHtml page
    check (html.contains fragment) s!"Markdown content: {source}\n{html}"
    let again ← IO.ofExcept (Pudding.Markdown.importPage "test.md" (Pudding.Markdown.exportPage page) "test")
    check (Pudding.toHtml again == html) s!"Markdown content round trip: {source}"
  check (PuddingDB.Wire.parseJson (String.ofList (List.replicate 1025 '[')) matches
    .error "JSON nesting limit exceeded") "JSON depth limit"
  check (PuddingDB.Wire.parseJson ("\"\\\"" ++ String.ofList (List.replicate 2000 '[') ++ "\"")).isOk
    "brackets inside strings are not nesting"
  IO.FS.withTempDir fun uiRoot => do
    let stage := uiRoot / ".pudding-render"
    IO.FS.createDirAll (stage / "dist")
    check ((← Pudding.UI.publish uiRoot decoded) == 2) "publish after an interrupted build"
    -- Simulate a crash after the old site moved aside and before the new one replaced it.
    IO.FS.createDir stage
    IO.FS.rename (uiRoot / "dist") (stage / "previous")
    let bad := { decoded with pages := #[{ route := "../escape.html", title := "", blocks := #[] }] }
    let rejected ← try
      discard <| Pudding.UI.publish uiRoot bad
      pure false
    catch _ => pure true
    check rejected "reject invalid route after recovery"
    check ((← IO.FS.readFile (uiRoot / "dist" / "native.html")) == nativeHtml) "recover the previous site"
    check (!(← stage.pathExists)) "clean up the recovered stage"
  IO.println "All database and site checks passed."
