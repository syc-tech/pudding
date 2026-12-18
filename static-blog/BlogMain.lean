import PuddingCore.BlogSite
import PuddingCore.Blog
import PuddingCore.Outline

open Lean Pudding

private abbrev CupCache := IO.Ref (Std.HashMap String String)

private def validId (s : String) : Bool :=
  s.length == 64 && s.all (fun c => c.isHexDigit && !c.isUpper)

/-- Only the builder selects the trusted publisher. Posts supply stable IDs.
Read each module once per invocation, without a persistent consumer cache. -/
private def readCup (cache : CupCache) (slug ref : String) : IO String := do
  let [gid, mid] := ref.splitOn "/" | throw (IO.userError s!"{slug}: expected CUP_ID/MODULE_ID")
  unless validId gid && validId mid do
    throw (IO.userError s!"{slug}: invalid Cup or module ID")
  if let some source := (← cache.get)[ref]? then return source
  let root := (← IO.getEnv "PUDDING_CUP_SOURCE").getD ""
  if root.isEmpty then throw (IO.userError s!"{slug}: set PUDDING_CUP_SOURCE for {ref}")
  let file := ref ++ ".md"
  let source ← if root.startsWith "https://" then do
      let response ← IO.Process.output { cmd := "curl", args := #[
        "-q", "--silent", "--show-error", "--fail", "--location", "--max-redirs", "0",
        "--proto", "=https", "--max-time", "20", "--max-filesize", "12000", "--",
        root ++ (if root.endsWith "/" then "" else "/") ++ file] }
      unless response.exitCode == 0 do
        throw (IO.userError s!"{slug}: cannot load Cup {ref}: {response.stderr}")
      pure response.stdout
    else do
      let path := System.FilePath.mk root / file
      unless ← path.pathExists do throw (IO.userError s!"{slug}: missing Cup {ref}")
      IO.FS.readFile path
  if source.trimAscii.isEmpty || source.utf8ByteSize > 12000 then
    throw (IO.userError s!"{slug}: invalid Cup excerpt {ref}")
  cache.modify (·.insert ref source)
  return source

private def compose (cache : CupCache) (post : Blog.Post) : IO Page := do
  let blocks ← IO.ofExcept (Markdown.parsePost post.content (html := true))
  let mut body := #[]
  for block in blocks do
    if let .code "cup" ref := block then
      let source ← readCup cache post.slug ref.trimAscii.toString
      -- The guest excerpt gets its own environment and cannot recursively include files.
      let guest ← IO.ofExcept (Markdown.parsePost source)
      body := body.push (.quote (Outline.fillBlocks (Outline.Env.enter {} guest) (fun _ => none) guest.toList))
    else body := body.push block
  let title := if post.title.isEmpty then post.slug else post.title
  let page : Page := ⟨"blog/" ++ post.slug ++ "/index.html", title,
    Outline.fillBlocks (Outline.Env.enter {} body) (fun _ => none) body.toList⟩
  discard <| IO.ofExcept page.checkedPath
  return page

def renderPost (post : Blog.Post) (page : Page) : Json :=
  let html := String.intercalate "\n" (page.blocks.toList.map toHtml)
  let metadata := Json.mkObj [("title", toJson page.title), ("summary", toJson post.summary),
    ("image", toJson post.image), ("date", toJson post.date), ("draft", toJson post.draft)]
  Json.mkObj [("slug", toJson post.slug), ("meta", metadata),
    ("path", toJson ("/blog/" ++ post.slug)), ("html", toJson html),
    ("excerpt", toJson (post.content.take 600).toString)]

def main (args : List String) : IO Unit := do
  if let ["--documents", dir] := args then
    return ← IO.println (toJson (← Blog.documents dir)).compress
  if let ["--save", dir] := args then
    let edit : Blog.Edit ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd) >>= fromJson?)
    return ← Blog.save dir edit
  if let ["--preview"] := args then
    let post : Blog.Post ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd) >>= fromJson?)
    let page ← compose (← IO.mkRef {}) post
    return ← IO.println (renderPost post page).compress
  if let ["--layout", templates, output, mode] := args then
    let data ← (← IO.getStdin).readToEnd
    let cards ← IO.ofExcept (Json.parse data >>= fromJson?)
    return ← BlogSite.render templates output cards (mode == "dev")
  let dir :: flags := args | throw (IO.userError "usage: pudding-blog POSTS_DIR [--drafts] [--api]")
  unless flags.all (fun f => f == "--drafts" || f == "--api") do throw (IO.userError "unknown option")
  let posts ← Blog.query dir
  let visible := posts.filter fun p => !p.draft || flags.contains "--drafts"
  let cache ← IO.mkRef ({} : Std.HashMap String String)
  let pages ← visible.mapM (compose cache)
  let data := if flags.contains "--api" then
      toJson (API.SiteResponse.mk (pages.map API.PageResponse.ofPage))
    else toJson (visible.zipWith renderPost pages)
  IO.println data.compress
