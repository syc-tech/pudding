import PuddingDB.Repo
import PuddingDB.Ejected
import PuddingCore.YamlFormat

namespace Pudding.Blog
open PuddingDB

structure Post where
  slug : String
  title : String
  date : String
  summary : String
  image : String
  draft : Bool
  content : String
  deriving Encode, Decode, BEq, Lean.ToJson, Lean.FromJson

private def split (text : String) : Except String (String × String × String) := do
  let newline := if text.startsWith "---\r\n" then "\r\n" else "\n"
  let "---" :: rest := text.splitOn newline | throw "expected YAML front matter"
  let some n := rest.idxOf? "---" | throw "unterminated front matter"
  return ("\n".intercalate (rest.take n) ++ "\n", newline.intercalate (rest.drop (n+1)), newline)

def parse (slug text : String) : Except String Post := do
  let (yaml, content, _) ← split text
  let some (.ctor "Yaml.map" fields, _) := YamlFormat.parseDoc yaml | throw "invalid YAML mapping"
  let get := fun (k : String) => fields.toList.lookup k
  let stringField := fun (k : String) => match get k with
    | some (.str s) => Except.ok s
    | none => .ok ""
    | _ => .error s!"expected a string for {k}"
  let draft ← match get "draft" with
    | some v => (decode v : Except String Bool)
    | none => pure false
  let title ← stringField "title"
  if !draft && title.trimAscii.isEmpty then throw "missing title"
  return ⟨slug, title, ← stringField "date", ← stringField "summary", ← stringField "image", draft, content⟩

private def printPost (slug old : String) (p : Post) : Except String String := do
  if p.slug != slug then throw "rename the file to change its slug"
  let (yaml, _, newline) ← split old
  let some (.ctor "Yaml.map" fields, layout) := YamlFormat.parseDoc yaml | throw "invalid YAML mapping"
  let mut updated := fields
  for (key, value) in [("title", encode p.title), ("date", encode p.date),
      ("summary", encode p.summary), ("image", encode p.image), ("draft", encode p.draft)] do
    if let some i := updated.findIdx? (·.1 == key) then
      updated := updated.set! i (key, value)
    else if value != .str "" && value != encode false then
      updated := updated.push (key, value)
  let some header := YamlFormat.printDoc (.ctor "Yaml.map" updated) layout | throw "cannot print YAML"
  return ("---\n" ++ header ++ "---\n").replace "\n" newline ++ p.content

def entry (path : System.FilePath) (slug : String) : Ejected Post :=
  ⟨path, parse slug, printPost slug⟩

/-- Each file is one addressable object. Reject ambiguous routes before publishing. -/
def entries (dir : System.FilePath) : IO (Array (Ejected Post)) := do
  let mut files := #[]
  let mut seen : Std.HashSet String := {}
  for file in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let name := file.fileName
    let kind := (← file.path.symlinkMetadata).type
    let folder := kind == .dir
    let path := if folder then file.path / "index.md" else file.path
    if folder then
      unless ← path.pathExists do continue
      unless (← path.symlinkMetadata).type == .file do continue
    else unless kind == .file && name.endsWith ".md" do continue
    let slug := if folder then name else (name.dropEnd 3).toString
    unless Markdown.validName slug && !seen.contains slug.toLower do
      throw (IO.userError s!"invalid or duplicate post slug: {slug}")
    seen := seen.insert slug.toLower
    files := files.push (entry path slug)
  return files

/-- Optional persistent objects live alongside the ejected modules.
Opening a Markdown-only project never creates a database. -/
private def dbPath (dir : System.FilePath) := dir / "posts.pudding"

private def stored (dir : System.FilePath) : IO (Array Post) := do
  let path := dbPath dir
  unless ← path.pathExists do return #[]
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError "invalid posts database")
  let log ← PuddingDB.Log.Log.open path
  let some head ← Repo.head? log | return #[]
  (← Repo.members log head "posts").mapM fun value => IO.ofExcept (decode value)

structure Document where
  post : Post
  storage : String
  deriving Lean.ToJson, Lean.FromJson, BEq

def documents (dir : System.FilePath) : IO (Array Document) := do
  let mut docs ← (← entries dir).mapM fun e => do
    return Document.mk (← e.read) "markdown"
  let mut seen := Std.HashSet.ofArray (docs.map (·.post.slug.toLower))
  for p in ← stored dir do
    unless Markdown.validName p.slug && !seen.contains p.slug.toLower do
      throw (IO.userError s!"invalid or duplicate post slug: {p.slug}")
    seen := seen.insert p.slug.toLower
    docs := docs.push ⟨p, "database"⟩
  return docs

structure Edit where
  previous : Option Document
  next : Document
  deriving Lean.FromJson

def save (dir : System.FilePath) (edit : Edit) : IO Unit := do
  let p := edit.next.post
  unless Markdown.validName p.slug && !p.title.trimAscii.isEmpty do
    throw (IO.userError "provide a valid slug and a title")
  let current := (← documents dir).find? (·.post.slug.toLower == p.slug.toLower)
  unless current == edit.previous do throw (IO.userError "post changed or slug taken; reload before saving")
  if let some old := current then
    unless old.storage == edit.next.storage && old.post.slug == p.slug do
      throw (IO.userError "cannot change storage or slug on save")
    if old == edit.next then return
  match edit.next.storage with
  | "markdown" =>
    if let some old := current then
      for e in ← entries dir do
        if (← e.read).slug == p.slug then
          return ← e.update (fun before => if before == old.post then .ok p else .error "post changed")
      throw (IO.userError "post disappeared")
    let text ← IO.ofExcept (printPost p.slug "---\ntitle: draft\n---\n" p)
    unless (← IO.ofExcept (parse p.slug text)) == p do throw (IO.userError "cannot round-trip post")
    let file ← IO.FS.Handle.mk (dir / (p.slug ++ ".md")) .writeNew
    file.putStr text
    file.flush
  | "database" =>
    let log ← PuddingDB.Log.Log.open (dbPath dir) (writable := true)
    let remove := current.toArray.map fun d => encode d.post
    let value ← IO.ofExcept (toValue p)
    discard <| Repo.commit log "pudding dev" ("Save " ++ p.slug)
      #[{ scope := "posts", remove, add := #[value] }]
  | _ => throw (IO.userError "unknown storage")

def query (dir : System.FilePath) (base := Store.empty) : IO (Array Post) := do
  let mut db := base
  for doc in ← documents dir do
    db ← IO.ofExcept (db.insert doc.post "posts")
  IO.ofExcept (db.query Post "posts")

end Pudding.Blog
