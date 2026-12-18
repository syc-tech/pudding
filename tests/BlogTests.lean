import PuddingCore.Blog
import PuddingCore.Files
import PuddingCore.Render
open Pudding PuddingDB PuddingDB.History PuddingDB.Repo

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def posts (dir : System.FilePath) : IO Unit := do
  let path := dir / "test.md"
  let source := "---\ntitle: \"Test\"\ndraft: true\nextra: kept\n---\nHello\n"
  IO.FS.writeFile path source
  let file := Blog.entry path "test"
  let base ← IO.ofExcept (Store.empty.insert ({ (← file.read) with slug := "local" } : Blog.Post) "posts")
  check ((← Blog.query dir base).size == 2) "local and external entries in one query"
  file.update fun p => .ok { p with draft := false, content := "New\n" }
  check ((← IO.FS.readFile path) == ((source.replace "true" "false").replace "Hello" "New"))
    "write through, keeping unrelated front matter"
  IO.FS.writeFile path (source.replace "Test" "Changed")
  let #[post] ← Blog.query dir | throw (IO.userError "expected one post")
  check (post.title == "Changed" && post.draft) "reread the file on query"
  check (!(← (dir / ".pudding").pathExists)) "no persistent database"
  let blocks ← IO.ofExcept (Markdown.parsePost
    "<details>\n<summary>Read *more*</summary>\nBody\n</details>\n\n<script>alert(1)</script> <b onclick='x'>x</b>" true)
  let html := String.join (blocks.toList.map toHtml)
  check (html.contains "<details><summary>Read <em>more</em></summary><p>" &&
    html.contains "</p></details>" && !html.contains "<script" && !html.contains "<b onclick") html

private def document (source : String) : IO HtmlFormat.Document := do
  let (v, l) := HtmlFormat.format.parse source
  check (HtmlFormat.format.print v l == some source) "HTML changed on round trip"
  IO.ofExcept (decode v)

private def htmlFiles (root : System.FilePath) : IO Unit := do
  let site := root / "site"
  IO.FS.createDirAll site
  let path := site / "example.html"
  let source := "<!DOCTYPE html>\r\n<!--keep-->\n<DIV  id = 'one' hidden><b>A &amp; B</b><br/></DIV>\n"
  let doc ← document source
  let .element "div" attrs #[.element "b" _ #[.text "A & B"], .element "br" _ #[]] := doc.children[4]!
    | throw (IO.userError "expected structured markup")
  check (attrs == #[⟨"id", some "one"⟩, ⟨"hidden", none⟩]) "attribute query"
  for sample in ["", "<ul><li>x<li>y</ul>", "<style>p { color: red }</style>",
      "<script>if (x < y && y > z) foo()</script>", "<img alt='a > b' src=x>",
      "<textarea>a &lt; b</textarea>", "<title>☕</title>", "<p>1 < 3 &amp; 3 > 2</p>"] do
    discard <| document sample
  let (raw, layout) := HtmlFormat.format.parse "<!--unterminated"
  check (layout.isNone && HtmlFormat.format.print raw layout == some "<!--unterminated") "raw fallback"
  IO.FS.writeFile path source
  discard <| Files.sync root site (Auth.Owner.commandLine "test")
  let head ← Version.current root
  let some target ← head.pointer? Files.scope "example.html" | throw (IO.userError "no HTML file")
  let elements : Rule := {
    source := .ctor "Pudding.HtmlFormat.Node.element" [
      ("attributes", .var 0), ("children", .var 1), ("name", .var 2)]
    view := .var 2 }
  check ((elements.occurrences target.value).map Prod.snd == #[.str "div", .str "b", .str "br"])
    "query nested element names"
  let db ← IO.ofExcept (Store.empty.insertValue Files.scope target.value)
  let #[stored] ← IO.ofExcept (db.query HtmlFormat.Document Files.scope) | throw (IO.userError "typed query")
  check (stored == doc) "typed document"
  let edited := stored.children.modify 4 fun
    | .element tag as cs => .element tag (as.set! 0 ⟨"id", some "two"⟩)
        (cs.set! 0 (.element "b" #[] #[.text "C < D"]))
    | other => other
  let value := encode (HtmlFormat.Document.mk edited)
  let move : Move := ⟨Files.scope, "example.html", some { target with value }⟩
  let tx : Transaction := { base := head.id, message := "edit HTML", changes := #[], moves := some #[move] }
  let .ok _ ← publish root "test" tx | throw (IO.userError "edit failed")
  discard <| Files.sync root site (Auth.Owner.commandLine "test")
  check ((← IO.FS.readFile path) == ((source.replace "one" "two").replace "A &amp; B" "C &lt; D"))
    "HTML edit preserves layout"

def main (args : List String) : IO Unit := do
  IO.FS.withTempDir posts
  IO.FS.withTempDir htmlFiles
  for file in args do discard <| document (← IO.FS.readFile file)
  IO.println "Blog and HTML tests passed"
