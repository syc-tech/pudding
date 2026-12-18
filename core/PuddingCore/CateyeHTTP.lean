import PuddingCore.AuthHTTP
import Cateye.Viewer

/-! Cateye inside the site: `GET /cateye` is the diagram viewer, with types as objects and functions as
arrows. It shows the graph that `lake exe cateye` last wrote to `.cateye/graph.json` in the site's folder,
and Cateye's examples when there is none. The graph holds the site's Lean source, so only editors see it. -/

namespace Pudding.Diagrams
open Std Http Async Lean Web

/-- The graph to show: the site's own, with the examples beside it, or the examples alone. -/
def graph (root : System.FilePath) : IO String := do
  let file := root / ".cateye" / "graph.json"
  unless ← file.pathExists do return Cateye.Viewer.demos
  let .ok (site : Lean.Json) := Lean.Json.parse (← IO.FS.readFile file) | return Cateye.Viewer.demos
  let .ok (bundle : Lean.Json) := Lean.Json.parse Cateye.Viewer.demos | return site.compress
  match bundle.getObjVal? "demos" with
  | .ok demos => return (site.setObjVal! "demos" demos).compress
  | .error _ => return site.compress

def endpoint (root : System.FilePath) : Endpoint := fun parts req => do
  let ["cateye"] := parts.toList | return none
  unless req.line.method == .get || req.line.method == .head do return none
  let some p ← requestPrincipal root req
    | return some (← ((Response.withStatus .seeOther).header! "Location" "/account?next=/cateye").text "")
  let editor ← Auth.reading root fun _ c => pure (c.edit? p.user.id).isSome
  unless editor do return some (← Response.forbidden.text "Editor access required")
  return some (← (Response.ok.header! "Cache-Control" "no-store").html (Cateye.Viewer.page (← graph root)))

end Pudding.Diagrams
