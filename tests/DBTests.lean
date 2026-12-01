import PuddingCore
import PuddingCore.Server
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

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

private def lookup [Decode α] [HasSchema α] (db : Store) : Except String (Array α) :=
  db.query α

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "test.pudding"
  let item : First := ⟨#["shared", "shared"]⟩
  let db := Store.empty.insert item
  check (db.nodeCount == 2) "expected one sequence and one constructor node"
  check ((db.insert item).nodeCount == 2) "equal objects should reuse all nodes"
  let db := db.insert (Second.mk item.labels)
  check (db.nodeCount == 3) "different constructors should share their arguments"
  let db := db.insert (Pair.mk item item)
  check (db.nodeCount == 4) "repeated nested objects should be stored once"
  let before := db.nodeCount
  let db := (db.insert (#[] : Array Nat)).insert (#[] : Array Bool)
  check (db.nodeCount == before + 1) "one empty array"
  let db := (db.insert (#[true] : Array Bool)).insert (#[7] : Array Nat)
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
  let next := db.insert (First.mk #["shared", "next"])
  check (next.nodeCount == db.nodeCount + 2) "partial structural sharing"
  next.save path
  check ((← IO.ofExcept ((← Store.load path).query First)).size == 2) "snapshot replacement"
  let sample := "PUDDING-DB 2\nT [0,\"@\",\"First.mk\"]\nT [0,\"name\",\"example\"]\n" ++
    "T [1,\"@\",\"Pair.mk\"]\nT [1,\"left\",[0]]\nT [1,\"right\",[0]]\nR [\"main\",[1]]\nEND 5 1\n"
  IO.FS.writeFile path sample
  let loaded ← Store.load path
  check (loaded.nodeCount == 2 && (loaded.roots "main").size == 1) "load the documented format"
  loaded.save path
  check ((← IO.FS.readFile path) == sample) "save the documented format"
  for (bad, reason) in [("", "trailer"), ("T [0,[\"@\",\"A\"]]\nEND 1 0\n", "expected a triple"),
      ("T [0,\"x\",1]\nEND 1 0\n", "argument before constructor"),
      ("T [0,\"@\",\"A\"]\nT [0,\"x\",[0]]\nEND 2 0\n", "invalid node reference"),
      ("T [0,\"@\",\"A\"]\nT [1,\"@\",\"A\"]\nEND 2 0\n", "duplicate node"),
      ("T [0,\"@\",\"A\"]\nT [0,\"y\",1]\nT [0,\"x\",1]\nEND 3 0\n", "unordered"),
      ("T [0,\"@\",\"[]\"]\nT [0,\"1\",5]\nEND 2 0\n", "sequence positions"),
      ("T [1,\"@\",\"A\"]\nEND 1 0\n", "unexpected subject"),
      ("R [\"main\",[0]]\nEND 0 1\n", "invalid root reference"),
      ("R [\"main\",1]\nR [\"main\",1]\nEND 0 2\n", "duplicate root"),
      ("R [\"main\",1]\nT [0,\"@\",\"A\"]\nEND 1 1\n", "triple after roots"),
      ("T [0,\"@\",\"A\"]\nEND 2 0\n", "trailer"), ("oops\nEND 0 0\n", "unknown record")] do
    IO.FS.writeFile path ("PUDDING-DB 2\n" ++ bad)
    let message ← try
      discard <| Store.load path
      pure "accepted"
    catch e => pure (toString e)
    check (message.contains reason) s!"invalid file, expected {reason}: {message}"
  IO.FS.writeFile path "PUDDING-DB 1\nEND 0 0\n"
  let message ← try
    discard <| Store.load path
    pure "accepted"
  catch e => pure (toString e)
  check (message.contains "older typed format") "explain how to handle older files"
  check ((← IO.FS.readFile path) == "PUDDING-DB 1\nEND 0 0\n") "leave older files unchanged"
  -- A stored value can look like a revision without affecting history.
  IO.FS.withTempDir fun site => do
    let fake : History.Revision := ⟨none, none, "x", "fake", #[]⟩
    let j ← History.Journal.load site
    let tx : History.Transaction := { base := j.head, message := "m", changes := #[{ scope := "main", add := #[encode fake] }] }
    let .ok _ ← History.publish site "test" tx | throw (IO.userError "commit revision-shaped value")
    check ((← History.Journal.load site).data.contains "main" (encode fake)) "revision-shaped user value"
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
  discard <| IO.ofExcept (← w.publish dir ((snapshot.insert native publicScope).insert item) "test" "Add native page")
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
