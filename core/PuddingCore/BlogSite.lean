import PuddingCore.Render

/-! Static blog layouts. Site templates and rendered body fragments are trusted.
All titles, summaries, dates and other content fields are escaped at insertion. -/
namespace Pudding.BlogSite
open Lean

structure Card where
  slug : String
  title : String
  date : String
  description : String
  excerpt : String
  image : String
  draft : Bool
  html : String
  deriving FromJson

structure PageSpec where
  path : String
  title : String
  template : String
  deriving FromJson

structure Site where
  title : String
  listing : String
  listingTitle : String
  pages : Array PageSpec
  deriving FromJson

private def escape (s : String) := toHtml (Inline.text s)

-- Substitute once. A post containing template syntax stays literal.
private def fill (source : String) (fields : List (String × String)) : IO String := do
  let first :: rest := source.splitOn "{{" | return source
  let mut out := first
  for part in rest do
    let key := (part.takeWhile (· != '}')).toString
    let tail := part.drop key.length
    let some value := fields.lookup key | throw (IO.userError s!"unknown layout field {key}")
    unless tail.startsWith "}}" do throw (IO.userError "unterminated layout field")
    out := out ++ value ++ (tail.drop 2).toString
  return out

def render (dir out : System.FilePath) (cards : Array Card) (dev : Bool) : IO Unit := do
  let read := fun (name : String) => IO.FS.readFile (dir / name)
  let site : Site ← IO.ofExcept (Json.parse (← read "site.json") >>= fromJson?)
  let layout ← read "index.html"
  let post ← read "post.html"
  let item ← read "item.html"
  let image ← read "image.html"
  let mut pages := site.pages
  let devLinks ← if dev && (← (dir / "dev.json").pathExists) then do
      let extra : Array PageSpec ← IO.ofExcept (Json.parse (← read "dev.json") >>= fromJson?)
      pages := pages ++ extra
      read "dev-links.html"
    else pure ""
  let write := fun (path title description content : String) => do
    let route := if path == "/404" then "404.html" else if path == "/" then "index.html"
      else (path.dropPrefix "/").toString ++ "/index.html"
    let dest := out / (← IO.ofExcept (checkedRoute route))
    if let some parent := dest.parent then IO.FS.createDirAll parent
    let title := if title.isEmpty then site.title else title ++ " | " ++ site.title
    let metaTag := if description.isEmpty then "" else
      "<meta name=\"description\" content=\"" ++ escape description ++ "\">"
    let html ← fill layout [("title", escape title), ("description", metaTag),
      ("content", content), ("devLinks", devLinks)]
    let file ← IO.FS.Handle.mk dest .writeNew
    file.putStr html
  let mut published := ""
  let mut drafts := ""
  for card in cards do
    if card.draft && !dev then continue
    let path := "/blog/" ++ card.slug
    let fields := [("path", escape path), ("title", escape card.title), ("slug", escape card.slug),
      ("date", escape card.date), ("excerpt", escape card.excerpt)]
    let thumb ← if card.image.isEmpty || card.image == "/blog-images/default.png" then pure ""
      else fill image (("src", escape card.image) :: fields)
    let row ← fill item (("image", thumb) :: fields)
    if card.draft then drafts := drafts ++ row else published := published ++ row
    write path card.title card.description (← fill post (("body", card.html) :: fields))
  write site.listing site.listingTitle "" (← fill (← read "list.html") [("items", published)])
  for page in pages do
    write page.path page.title "" (← fill (← read page.template) [("items", drafts)])

end Pudding.BlogSite
