import PuddingCore.Markdown
import PuddingCore.YamlFormat

/-! Markdown from another site, such as a post kept on GitHub. The server fetches it, parses it with the
same parser as everything else, and the notebook keeps the result as a `Source`: blocks, not text. A page
that includes it is then an ordinary page, rendered the same way, and it does not change when the file
does until someone refreshes it, which needs everyone's agreement again before it is shared.

Only `https://` addresses on the hosts in `PUDDING_INCLUDE_HOSTS` (by default GitHub's) are fetched, with
no redirects, a time limit and a size limit, so a notebook cannot make the server read anything else. -/

namespace Pudding.Include
open PuddingDB

/-- A fetched copy of a file. -/
structure Source where
  url : String
  /-- The title from the file's front matter, or "". -/
  title : String
  blocks : Array Block
  /-- When it was fetched, in seconds since 1970. -/
  fetched : Nat
  deriving Inhabited, BEq, Encode, Decode

def defaultHosts : List String := ["raw.githubusercontent.com", "gist.githubusercontent.com"]

/-- The host of an `https://` URL, if it has a plain one: no user, port or odd characters. -/
def hostOf (url : String) : Option String := do
  guard (url.startsWith "https://")
  let rest := (url.drop 8).toString
  let host := (rest.splitOn "/").head!
  guard (!host.isEmpty && host.all fun c => c.isAlphanum || c == '-' || c == '.')
  return host.toLower

/-- Where to fetch a file from. A GitHub page for a file, `github.com/OWNER/REPO/blob/BRANCH/PATH`, is
fetched from its raw address. -/
def rawUrl (url : String) : String :=
  match (url.dropPrefix "https://github.com/").toString.splitOn "/" with
  | owner :: repo :: kind :: rest =>
    if url.startsWith "https://github.com/" && (kind == "blob" || kind == "raw") && rest.length ≥ 2 then
      s!"https://raw.githubusercontent.com/{owner}/{repo}/{"/".intercalate rest}"
    else url
  | _ => url

def allowedHosts : IO (List String) := do
  match ← IO.getEnv "PUDDING_INCLUDE_HOSTS" with
  | some v => return (v.splitOn ",").map (·.trimAscii.toString.toLower) |>.filter (!·.isEmpty)
  | none => return defaultHosts

/-- Split off YAML front matter between `---` lines at the start, and read its `title`. -/
def frontMatter (text : String) : String × String :=
  let lines := text.splitOn "\n"
  match lines with
  | first :: rest =>
    if first.trimAsciiEnd.toString != "---" then ("", text) else
    match rest.findIdx? (fun l => l.trimAsciiEnd.toString == "---" || l.trimAsciiEnd.toString == "...") with
    | none => ("", text)
    | some n =>
      let yaml := "\n".intercalate (rest.take n) ++ "\n"
      let body := "\n".intercalate (rest.drop (n + 1))
      let title := match YamlFormat.parseDoc yaml with
        | some (.ctor "Yaml.map" fields, _) => match fields.find? (·.1 == "title") with
          | some (_, .str t) => t
          | _ => ""
        | _ => ""
      (title, body)
  | [] => ("", text)

/-- A link or image address in the file, made absolute. Images come from the raw file's folder; links to
other files on GitHub go to GitHub's page for them, where they can be read. -/
def resolve (raw : String) (image : Bool) (target : String) : String :=
  if target.isEmpty || target.startsWith "#" || target.contains ':' || target.startsWith "//" then target else
  let folder := (raw.splitOn "/").dropLast |> "/".intercalate
  let absolute := folder ++ "/" ++ (target.dropPrefix "./").toString
  if image then absolute else
  match (absolute.dropPrefix "https://raw.githubusercontent.com/").toString.splitOn "/" with
  | owner :: repo :: branch :: rest =>
    if absolute.startsWith "https://raw.githubusercontent.com/" then
      s!"https://github.com/{owner}/{repo}/blob/{branch}/{"/".intercalate rest}"
    else absolute
  | _ => absolute

partial def resolveInline (raw : String) : Inline → Inline
  | .link url title xs => .link (resolve raw false url) title (xs.map (resolveInline raw))
  | .image url title xs => .image (resolve raw true url) title (xs.map (resolveInline raw))
  | .strong xs => .strong (xs.map (resolveInline raw))
  | .emphasis xs => .emphasis (xs.map (resolveInline raw))
  | .strike xs => .strike (xs.map (resolveInline raw))
  | x => x

partial def resolveBlock (raw : String) : Block → Block
  | .paragraph xs => .paragraph (xs.map (resolveInline raw))
  | .heading n xs => .heading n (xs.map (resolveInline raw))
  | .quote bs => .quote (bs.map (resolveBlock raw))
  | .list s t items => .list s t (items.map fun i => { i with blocks := i.blocks.map (resolveBlock raw) })
  | .table h rows => .table (h.map (·.map (resolveInline raw))) (rows.map (·.map (·.map (resolveInline raw))))
  | b => b

/-- Read a fetched file: its front matter's title, and its blocks with addresses made absolute. A title
in the front matter becomes the first heading, unless the file starts with one. -/
def read (raw text : String) (now : Nat) (url : String) : Except String Source := do
  let (title, body) := frontMatter text
  let blocks := (← Markdown.parsePost body).map (resolveBlock raw)
  let blocks := match blocks[0]?, title with
    | some (.heading 1 _), _ | _, "" => blocks
    | _, t => #[.heading 1 #[.text t]] ++ blocks
  return ⟨url, title, blocks, now⟩

/-- Fetch and read a file. -/
def fetch (url : String) : IO (Except String Source) := do
  let raw := rawUrl url
  let some host := hostOf raw | return .error "Only https:// addresses can be included."
  unless (← allowedHosts).contains host do
    return .error s!"{host} is not a site this server includes from. It includes from {", ".intercalate (← allowedHosts)}."
  let out ← IO.Process.output { cmd := "curl", args := #["--silent", "--show-error", "--fail", "--proto", "=https",
    "--max-time", "15", "--max-filesize", "1000000", "--", raw] }
  if out.exitCode != 0 then return .error s!"Could not fetch {url}: {out.stderr.trimAscii}"
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt.toNat
  return read raw out.stdout now url

/-- Every URL included in some blocks. -/
def urls (blocks : Array Block) : Array String :=
  blocks.filterMap fun | .include url => some url | _ => none

/-- Put each fetched copy in place of its include. -/
def expand (sources : Std.HashMap String Source) (blocks : Array Block) : Array Block :=
  blocks.flatMap fun
    | .include url => match sources.get? url with
      | some s => s.blocks
      | none => #[.include url]
    | b => #[b]

end Pudding.Include
