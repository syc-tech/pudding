import PuddingCore.Response
import PuddingCore.AssetVersion

namespace Pudding.Render

/-- Copy regular files in chunks so a site's videos need not fit in memory. -/
partial def copyStatic (source output : System.FilePath) : IO Unit := do
  unless ← source.pathExists do return
  unless (← source.symlinkMetadata).type == .dir do return
  IO.FS.createDirAll output
  for entry in ← source.readDir do
    if entry.fileName.startsWith "." then continue
    let dst := output / entry.fileName
    match (← entry.path.symlinkMetadata).type with
    | .dir => copyStatic entry.path dst
    | .file =>
      let src ← IO.FS.Handle.mk entry.path .read
      let out ← IO.FS.Handle.mk dst .writeNew
      repeat
        let chunk ← src.read 65536
        if chunk.isEmpty then break
        out.write chunk
    | _ => pure ()

end Pudding.Render

namespace Pudding

private def esc (s : String) : String :=
  ((((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;")

private def tag (name body : String) := "<" ++ name ++ ">" ++ body ++ "</" ++ name ++ ">"

private def attr (name value : String) := " " ++ name ++ "=\"" ++ esc value ++ "\""

/-- Allow relative URLs and a short list of schemes. Browsers ignore some whitespace and control
characters inside a scheme, so remove them all before checking it. -/
private def safeUrl (url : String) : Bool :=
  let s := String.ofList (url.toList.filter (fun c => c.toNat > 32))
  let head := (s.takeWhile (fun (c : Char) => !"/?#".contains c)).toString
  match head.splitOn ":" with
  | scheme :: _ :: _ => ["http", "https", "mailto", "tel"].contains scheme.toLower
  | _ => true

private def containerTag (s : String) : Bool :=
  ["<details>", "<details open>", "</details>", "<summary>", "</summary>",
   "<figure>", "</figure>", "<figcaption>", "</figcaption>", "<aside>", "</aside>",
   "<section>", "</section>", "<div>", "</div>", "<p>", "</p>", "<hr>", "<hr/>"].contains s

/-- Only known literal tags, never arbitrary attributes or executable markup. -/
private def renderTag (s : String) : String :=
  let t := s.toLower
  if containerTag t || ["<br>", "<br/>", "<br />"].contains t ||
      ["b", "i", "u", "s", "em", "strong", "mark", "sub", "sup", "kbd", "small",
       "abbr", "code", "span", "del", "ins", "q", "cite", "time"].any
        (fun name => t == "<" ++ name ++ ">" || t == "</" ++ name ++ ">") then t
  else esc s

private partial def inlineHtml : Inline → String
  | .text s => esc s
  | .htmlTag s => renderTag s
  | .entity s =>
    if s.startsWith "&" && s.endsWith ";" &&
        ((s.drop 1).dropEnd 1).toString.toList.all (fun c => c.isAlphanum || c == '#') then s else esc s
  | .code s => tag "code" (esc s)
  | .softBreak => "\n"
  | .hardBreak => "<br>\n"
  | .emphasis xs => tag "em" (body xs)
  | .strong xs => tag "strong" (body xs)
  | .strike xs => tag "del" (body xs)
  | .link url title xs => if !safeUrl url then body xs else "<a" ++ attr "href" url ++ titleAttr title ++ ">" ++ body xs ++ "</a>"
  | .image url title xs =>
    if !safeUrl url then esc (String.join (xs.toList.map Inline.plain)) else "<img" ++ attr "src" url ++ attr "alt" (String.join (xs.toList.map Inline.plain)) ++ titleAttr title ++ ">"
  -- The browser typesets math. Without script, the LaTeX source stays readable.
  | .math display macros tex =>
    "<span" ++ attr "class" (if display then "math display" else "math") ++
      (if macros.isEmpty then "" else attr "data-macros" macros) ++ ">" ++ esc tex ++ "</span>"
  | .hole name => "<span class=\"missing\">" ++ esc ("[[" ++ name ++ "]]") ++ "</span>"
where
  body (xs : Array Inline) := String.join (xs.toList.map inlineHtml)
  titleAttr s := if s.isEmpty then "" else attr "title" s

instance : ToHtml Inline := ⟨inlineHtml⟩

private def inlineBody (xs : Array Inline) := String.join (xs.toList.map toHtml)

-- Block tags can share a Markdown paragraph with prose. Close the implicit
-- paragraph at each boundary and keep summary and caption contents inline.
private def paragraphHtml (xs : Array Inline) : String := Id.run do
  let mut out := ""
  let mut body := ""
  let mut inlineOnly := false
  let flush := fun (s : String) (bare : Bool) =>
    if s.trimAscii.isEmpty then "" else if bare then s else tag "p" s
  for x in xs do
    if let .htmlTag raw := x then
      let t := raw.toLower
      if containerTag t then
        out := out ++ flush body inlineOnly ++ t
        body := ""
        inlineOnly := ["<summary>", "<figcaption>", "<p>"].contains t
        continue
    body := body ++ toHtml x
  return out ++ flush body inlineOnly

private partial def blockHtml : Block → String
  | .paragraph xs => paragraphHtml xs
  | .heading level xs => tag ("h" ++ toString (min 6 (max 1 level))) (inlineBody xs)
  | .code info value =>
    let lang := (info.takeWhile (fun (c : Char) => !c.isWhitespace)).toString
    let css := if lang.isEmpty then "" else attr "class" ("language-" ++ lang)
    tag "pre" ("<code" ++ css ++ ">" ++ esc value ++ "</code>")
  | .rule => "<hr>"
  | .quote xs => tag "blockquote" (String.intercalate "\n" (xs.toList.map blockHtml))
  | .list start tight items => Id.run do
    let mut body := ""
    for item in items do
      let check := match item.checked with
        | none => ""
        | some b => "<input type=\"checkbox\" disabled" ++ (if b then " checked" else "") ++ "> "
      let blocks := item.blocks.toList.map fun b => match b with
        | .paragraph xs => if tight then inlineBody xs else blockHtml b
        | _ => blockHtml b
      body := body ++ tag "li" (check ++ String.intercalate "\n" blocks)
    match start with
    | none => return tag "ul" body
    | some n => return "<ol" ++ (if n == 1 then "" else attr "start" (toString n)) ++ ">" ++ body ++ "</ol>"
  | .table header rows =>
    let row := fun name (cells : Array (Array Inline)) =>
      tag "tr" (String.join (cells.toList.map fun xs => tag name (inlineBody xs)))
    tag "table" (tag "thead" (row "th" header) ++ tag "tbody" (String.join (rows.toList.map (row "td"))))
  -- The browser lays out diagrams. Without script, the Penrose source stays readable.
  | .diagram domain style substance variation =>
    "<figure class=\"penrose\"" ++ attr "data-domain" domain ++ attr "data-style" style ++
      attr "data-variation" variation ++ ">" ++ tag "pre" (esc substance) ++ "</figure>"
  | .define _ => ""
  | .raw source => tag "pre" (esc source)
  -- A dataset folds away, and a chart is drawn from it in the browser.
  | .dataset name columns rows =>
    let cells := fun (cell : String) (r : Array String) => String.join (r.toList.map fun v => tag cell (esc v))
    "<details class=\"dataset\"" ++ attr "data-name" name ++ ">" ++
      tag "summary" (esc name ++ " · " ++ toString rows.size ++ " rows · " ++ esc (", ".intercalate columns.toList)) ++
      tag "table" (tag "thead" (tag "tr" (cells "th" columns)) ++ tag "tbody" (String.join (rows.toList.map fun r => tag "tr" (cells "td" r)))) ++
      "</details>"
  | .chart kind dataset x y title =>
    "<figure class=\"chart\"" ++ attr "data-kind" kind ++ attr "data-dataset" dataset ++ attr "data-x" x ++ attr "data-y" y ++
      attr "data-title" title ++ ">" ++ tag "figcaption" (esc (if title.isEmpty then y ++ " by " ++ x else title)) ++ "</figure>"
  -- Composing puts the fetched copy in place of an include, so this is only a link to where it is.
  | .include url => "<p class=\"missing\"><a" ++ attr "href" url ++ ">" ++ esc url ++ "</a></p>"
  | .hole name => "<p class=\"missing\">" ++ esc ("[[" ++ name ++ "]]") ++ "</p>"

instance : ToHtml Block := ⟨blockHtml⟩

instance : ToHtml API.PageResponse where
  toHtml page :=
    "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">" ++
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
    let body := String.intercalate "\n" (page.blocks.toList.map toHtml)
    -- Math and diagrams are drawn in the browser, from copies served with the site.
    let scripts := if (body.splitOn "class=\"math").length > 1 || (body.splitOn "class=\"penrose\"").length > 1 ||
        (body.splitOn "class=\"chart\"").length > 1 then
        let v := "?v=" ++ EditorAssets.version
        s!"<link rel=\"stylesheet\" href=\"/_pudding/katex.min.css{v}\"><script defer src=\"/_pudding/katex.min.js{v}\"></script>" ++
        s!"<script defer src=\"/_pudding/charts.js{v}\"></script><script type=\"module\" src=\"/_pudding/page.js{v}\"></script>" ++
        ""
      else ""
    let style := s!"<link rel=\"stylesheet\" href=\"/_pudding/page.css?v={EditorAssets.version}\">"
    tag "title" (esc page.title) ++ style ++ scripts ++ "</head><body id=\"top\">" ++ tag "main" body ++ "</body></html>\n"

instance : ToHtml Page where
  toHtml page := toHtml (API.PageResponse.ofPage page)

end Pudding
