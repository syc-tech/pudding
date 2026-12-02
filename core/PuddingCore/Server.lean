import Std.Http.Server
import PuddingCore.Render

namespace Pudding.Web
open Std Http Std.Async

private def mime (file : System.FilePath) : String :=
  match (file.extension.getD "").toLower with
  | "css" => "text/css"
  | "js" | "mjs" => "text/javascript"
  | "html" => "text/html; charset=utf-8"
  | "json" => "application/json"
  | "txt" => "text/plain; charset=utf-8"
  | "jpg" | "jpeg" => "image/jpeg"
  | "png" => "image/png"
  | "gif" => "image/gif"
  | "svg" => "image/svg+xml"
  | "webp" => "image/webp"
  | "ico" => "image/x-icon"
  | "mp4" => "video/mp4"
  | "webm" => "video/webm"
  | "mp3" => "audio/mpeg"
  | "wav" => "audio/wav"
  | "ogg" => "audio/ogg"
  | "pdf" => "application/pdf"
  | "woff2" => "font/woff2"
  | _ => "application/octet-stream"

private def routeParts (path : URI.Path) : Option (Array String) := do
  guard path.absolute
  let mut parts := #[]
  for segment in path.segments do
    let part ← segment.decode
    guard (!part.startsWith "." && !part.contains '/' && !part.contains '\\' &&
      !part.contains ':' && !part.toList.any (fun c => c.toNat < 32))
    parts := parts.push part
  if parts.isEmpty || parts.back? == some "" then
    parts := parts.pop.push "index.html"
  guard (!parts.any String.isEmpty)
  return parts

private def asset (root : System.FilePath) (parts : Array String) : IO (Option System.FilePath) := do
  let mut path := root / "static"
  for part in parts do
    unless ← path.pathExists do return none
    unless (← path.symlinkMetadata).type == .dir do return none
    path := path / part
  unless ← path.pathExists do return none
  return if (← path.symlinkMetadata).type == .file then some path else none

abbrev Endpoint := Array String → Request Body.Stream → ContextAsync (Option (Response Body.Any))

/-- The HTTP frontend and JSON endpoint share the same backend response provider. -/
def handler (root : System.FilePath) (load : IO API.SiteResponse) (extra : Endpoint := fun _ _ => pure none) : Server.StatelessHandler :=
  Server.Handler.ofFn fun req => do
    let some parts := routeParts req.line.uri.path | return ← Response.notFound.text "Not found"
    try
      if let some reply ← extra parts req then return reply
      if req.line.method != .get && req.line.method != .head then
        return ← ((Response.withStatus .methodNotAllowed).header! "Allow" "GET, HEAD").text "Method not allowed"
      if parts == #["api", "site"] then
        return ← Response.ok.json (Lean.toJson (← load)).compress
      let route := String.intercalate "/" parts.toList
      -- `/space/page` is the page `space/page.html`.
      let route := if route.endsWith ".html" then route else route ++ ".html"
      let pages := (← load).pages
      if let some page := pages.find? (·.route == route) then
        return ← Response.ok.html (toHtml page)
      -- `/space` lists the pages published under it.
      if let #[space] := parts then
        let under := pages.filter (·.route.startsWith (space ++ "/"))
        if !under.isEmpty then
          let esc := fun (t : String) => ((t.replace "&" "&amp;").replace "<" "&lt;").replace "\"" "&quot;"
          let items := String.join (under.toList.map fun p =>
            s!"<li><a href=\"/{esc ((p.route.dropEnd 5).toString)}\">{esc p.title}</a></li>")
          return ← Response.ok.html (s!"<!doctype html><html lang=\"en\"><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>{esc space}</title>" ++
            s!"<main style=\"max-width:40rem;margin:3rem auto;padding:0 1rem;font:17px/1.6 system-ui,sans-serif\"><h1>/{esc space}</h1><ul>{items}</ul></main></html>")
      let some file ← asset root parts | return ← Response.notFound.text "Not found"
      let builder := Response.ok.header! "Content-Type" (mime file)
      let input ← IO.FS.Handle.mk file .read
      return ← builder.stream fun stream => do
        repeat
          let chunk ← input.read 65536
          if chunk.isEmpty then break
          stream.send { data := chunk }
    catch err =>
      IO.eprintln s!"Pudding request failed: {err}"
      return ← Response.internalServerError.text "Internal server error"

def serve (root : System.FilePath) (load : IO API.SiteResponse) (port : UInt16) (extra : Endpoint := fun _ _ => pure none) : IO Unit := do
  -- `PUDDING_HOST=0.0.0.0` serves other machines; put an HTTPS proxy in front and set `PUDDING_ORIGIN`.
  let host := match (← IO.getEnv "PUDDING_HOST").map (·.splitOn ".") with
    | some [a, b, c, d] => match a.toNat?, b.toNat?, c.toNat?, d.toNat? with
      | some a, some b, some c, some d => Net.IPv4Addr.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8
      | _, _, _, _ => .ofParts 127 0 0 1
    | _ => .ofParts 127 0 0 1
  let addr : Net.SocketAddress := .v4 ⟨host, port⟩
  let server ← (Server.serve addr (handler root load extra)).block
  IO.println s!"Serving Pudding at http://{server.localAddr.getD addr}"
  (← IO.getStdout).flush
  server.waitShutdown.block

end Pudding.Web
