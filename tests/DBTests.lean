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
  -- Compare every combination of bound positions with a plain scan.
  let triples := db.triples
  let index := db.tripleIndex
  for t in triples do
    for (s, p, o) in [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
        (true, false, false), (true, false, true), (true, true, false), (true, true, true)] do
      let found := index.find (if s then some t.subject else none) (if p then some t.predicate else none)
        (if o then some t.object else none)
      let expected := triples.filter fun u => (!s || u.subject == t.subject) &&
        (!p || u.predicate == t.predicate) && (!o || u.object == t.object)
      check (found.size == expected.size && expected.all found.contains) "triple index"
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
    let head := History.Head.start
    let tx : History.Transaction := { base := head.id, message := "m", changes := #[{ scope := "main", add := #[bad] }] }
    check (!(head.reconcile head.state tx).isOk) "commits reject invalid values"
  check (!(Store.empty.insert (Mismatched.mk "hi")).isOk) "an encoder must match its type"
  check (!(Store.empty.insert (Lossy.mk "hi")).isOk) "decoding must preserve the value"
  let good : Checked := ⟨"good", by native_decide⟩
  let refined ← IO.ofExcept (do
    (← Store.empty.insert good).insertValue "main" (.make (toString ``Checked.mk) #[("text", .str "")]))
  check ((← IO.ofExcept (refined.query Checked)).map (·.text) == #["good"]) "objects that fail a proof do not belong to the type"
  check ((schemaOf Checked).refined && !(schemaOf First).refined) "track proof fields"
  check (!(Query.plan "select * from T" (Json.mkObj []) [("T", schemaOf Checked)]).isOk) "SQL rejects proof fields"
  let x : Fixpoint.Term := .var 0
  let rules : List Fixpoint.Rule := [⟨⟨1, [x]⟩, [⟨0, [x]⟩]⟩, ⟨⟨2, [x]⟩, [⟨1, [x]⟩]⟩]
  let (exact, steps) ← IO.ofExcept (Fixpoint.solve rules [⟨0, [5]⟩, ⟨0, [5]⟩])
  check (exact.val.size == 3 && exact.val.contains ⟨2, [5]⟩) "solve a small program"
  for limit in [0:steps] do
    check (!(Fixpoint.solve rules [⟨0, [5]⟩] (some limit)).isOk) "every lower limit is an error, never a partial answer"
  check (Fixpoint.solve rules [⟨0, [5]⟩] (some steps)).isOk "the limit includes its last step"
  let broken ← IO.ofExcept (Store.empty.insertValue "main" (encode (Broken.mk "x")))
  check (!(broken.query Broken).isOk) "a broken decoder is still an error"
  let flags ← IO.ofExcept (Store.empty.insertValue "main" (.make "Flag.mk" #[("on", encode true), ("tag", .str "$x")]))
  let flag : Schema := { shapes := #[.sum #[("Flag.mk", #[("on", 1), ("tag", 1)])], .any] }
  for (on, tag, expected) in [(Json.bool true, "$$x", 1), (Json.mkObj [("Bool.true", Json.mkObj [])], "$$x", 1),
      (Json.bool false, "$$x", 0), (Json.bool true, "$$y", 0), (Json.bool true, "$any", 1)] do
    let program : Datalog.Program := ⟨#[⟨"flag", "Flag", #[".on", ".tag"]⟩],
      #[⟨⟨"out", #[toJson "yes"]⟩, #[⟨"flag", #[on, toJson tag]⟩]⟩], "out"⟩
    let result ← IO.ofExcept (← Datalog.run program [("Flag", flag)] flags.select .execute)
    let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "rows")
    check (rows.size == expected) s!"Datalog constants: {on.compress} {tag}"
  -- A stored value can look like a revision without affecting history.
  IO.FS.withTempDir fun site => do
    let fake : History.Revision := ⟨none, none, "x", "fake", "", #[]⟩
    let head ← History.Head.load site
    let tx : History.Transaction := { base := head.id, message := "m", changes := #[{ scope := "main", add := #[encode fake] }] }
    let .ok _ ← History.publish site "test" tx | throw (IO.userError "commit revision-shaped value")
    check ((← History.Head.load site).state.contains "main" (encode fake)) "revision-shaped user value"
  -- Compare every old version with a separate copy saved when that version was created.
  IO.FS.withTempDir fun site => do
    let names := #["head", "data:x", "main", ""]
    let snapshot := fun (s : Store) => s.scopes.map fun scope => (scope, s.roots scope)
    let publish := fun (changes : Array History.Change) => do
      let tx : History.Transaction := { base := (← History.Head.load site).id, message := "step", changes }
      match ← History.publish site "test" tx with
      | .ok id => return id
      | .error e => throw (IO.userError s!"publish: {repr e}")
    let first := (← History.Head.load site).id
    let mut expected := #[(first, snapshot Store.empty)]
    let mut model : Std.TreeMap String (Array Value) := {}
    let mut seed := 12345
    for step in [0:60] do
      let mut changes := #[]
      for scope in names do
        if scope.isEmpty then continue
        let old := model.getD scope #[]
        let mut add := #[]
        let mut remove := #[]
        for n in [0:8] do
          seed := (seed * 1103515245 + 12345) % 2147483648
          let value := Value.make "Row" #[("id", .int n), ("tags", .seq #[.str scope])]
          if (seed / 65536) % 3 == 0 then
            if old.contains value then remove := remove.push value else add := add.push value
        if step % 7 == 6 then
          add := #[]
          remove := old
        unless add.isEmpty && remove.isEmpty do
          changes := changes.push ⟨scope, add, remove.reverse⟩
          let next := old.filter (!remove.contains ·) ++ add
          model := if next.isEmpty then model.erase scope else model.insert scope next
      let id ← publish changes
      let state := (← History.Head.load site).state
      check (snapshot state == model.toArray) s!"current state after step {step}"
      unless changes.isEmpty do expected := expected.push (id, model.toArray)
    let head ← History.Head.load site
    for (id, old) in expected do
      let some (_, state) ← head.at? site id | throw (IO.userError "missing version")
      check (snapshot state == old) "old versions are restored exactly, including their order"
    for bad in ["", "../current", "x", String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'A')] do
      check ((← head.at? site bad).isNone) "unknown or unsafe commit IDs"
    -- An unused commit left by a crash is not part of history.
    let file := fun (id : String) => History.historyDir site / s!"{id}.pudding"
    let before ← IO.FS.readFile (History.currentPath site)
    let orphan ← publish #[{ scope := "main", add := #[.str "orphan"] }]
    IO.FS.writeFile (History.currentPath site) before
    let head ← History.Head.load site
    check (head.id == expected.back!.1 && (← head.at? site orphan).isNone) "ignore unused commit files"
    IO.FS.writeFile ((History.currentPath site).addExtension "writing") "interrupted"
    -- The current state and ordinary commits must not depend on older commit files.
    let saved ← expected.mapM fun (id, _) => do return (file id, ← IO.FS.readFile (file id))
    for (path, _) in saved do IO.FS.writeFile path "damaged"
    check ((← History.Head.load site).id == head.id) "read the current state without history"
    let next ← publish #[{ scope := "main", add := #[.str "after"] }]
    let head ← History.Head.load site
    check (head.id == next && (← head.state? site next).isSome) "commit without history"
    let fails := fun (act : IO Unit) => do
      try
        act
        pure false
      catch _ => pure true
    check (← fails (discard (head.at? site first))) "report damaged history"
    for (path, text) in saved do IO.FS.writeFile path text
    let some (_, oldest) ← head.at? site first | throw (IO.userError "missing first version")
    check oldest.isEmpty "read history again once it is repaired"
    let (middle, text) := saved[saved.size / 2]!
    IO.FS.writeFile middle (text.replace "\"step\"" "\"fake\"")
    check (← fails (discard (head.at? site first))) "detect an edited commit"
    IO.FS.writeFile middle text
    let some (r, state) ← head.at? site next | throw (IO.userError "missing head")
    for (added, reason) in [(0, "detect a wrong reverse diff"), (1000, "reject an oversized reverse diff")] do
      let undo : Array History.Undo := r.undo.map fun u => ⟨u.scope, added, u.restore⟩
      let wrong : History.Revision := { r with undo }
      check (!(wrong.revert state).isOk) reason
    IO.FS.removeFile (History.currentPath site)
    check (← fails (discard (History.Head.load site))) "never start over when the current state is missing"
  IO.FS.withTempDir fun site => do
    IO.FS.createDir (site / ".pudding")
    IO.FS.writeFile (site / ".pudding" / "history.pudding") "PUDDING-DB 3\nEND 0 0\n"
    let message ← try
      discard <| History.Head.load site
      pure "accepted"
    catch e => pure (toString e)
    check (message.contains "older history format") "never ignore an older history file"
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
  Pudding.importSite dir
  check ((← Pudding.buildSite dir) == 2) "first site build"
  let html ← IO.FS.readFile (dir / "dist" / "index.html")
  check (html.contains "<title>Example: A &amp; B</title>") "quoted YAML and escaped title"
  check (html.contains "<a href=\"guides/start.html\"><strong>Guide</strong></a>") "Markdown rendering"
  check ((← IO.FS.readBinFile (dir / "dist" / "assets" / "sample.bin")) == bytes) "binary asset copy"
  IO.FS.writeFile tpl "# {{ site.missing }}"
  let failed ← try
    Pudding.importSite dir
    pure false
  catch _ => pure true
  check failed "undefined template variable"
  check ((← IO.FS.readFile (dir / "dist" / "index.html")) == html) "preserve last successful build"
  IO.FS.removeFile tpl
  IO.FS.removeFile (assets / "sample.bin")
  Pudding.importSite dir
  check ((← Pudding.buildSite dir) == 1) "rebuild after removal"
  check (!(← (dir / "dist" / "index.html").pathExists)) "prune deleted page"
  check (!(← (dir / "dist" / "assets" / "sample.bin").pathExists)) "prune deleted asset"
  let w ← Pudding.checkout dir
  let snapshot := w.stored
  check ((← IO.ofExcept (snapshot.query Pudding.Page publicScope)) == #[{ pages[0]! with title := "Example: A & B" }]) "rebuilt site snapshot"
  let native : Pudding.Page := ⟨"native.html", "From Lean", #[.heading 1 #[.text "From Lean"],
    .paragraph #[.text "A & B ", .code "a`b"], .code "lean" "#check Nat\n"]⟩
  discard <| IO.ofExcept (← w.publish dir (← IO.ofExcept (do (← snapshot.insert native publicScope).insert item)) "test" "Add native page")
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
  Pudding.importSite dir
  let refreshed := (← Pudding.checkout dir).stored
  check ((← IO.ofExcept (refreshed.query First)) == #[item]) "preserve unrelated roots on import"
  check ((← IO.ofExcept (refreshed.query Pudding.Page publicScope)) == #[native]) "preserve native pages on import"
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
