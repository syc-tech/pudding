/-! The viewer as one HTML page. This module imports nothing, so a program can serve the viewer without
linking Lean's elaborator. -/

namespace Cateye.Viewer

/-- The bundled demo graphs, in the format the viewer reads. -/
def demos : String := include_str "../web/demos.json"

private def html : String := include_str "../web/index.html"
private def mathjax : String := include_str "../web/vendor/tex-svg-3.2.2.js"
private def mathjaxLicense : String := include_str "../web/vendor/LICENSE.MathJax"
private def scaffoldScript : String := include_str "../web/scaffold.js"
private def layoutScript : String := include_str "../web/layout.js"

/-- The viewer showing the graph `json`. The page needs no other file and no network. -/
def page (json : String) : String :=
  let html := (html.replace "__CATEYE_DATA__" (json.replace "<" "\\u003c")).replace
    "__CATEYE_MATHJAX__" (mathjax.replace "</script" "<\\/script")
  let html := html.replace "__CATEYE_MATHJAX_LICENSE__" mathjaxLicense
  let html := html.replace "__CATEYE_LAYOUT__" layoutScript
  html.replace "__CATEYE_SCAFFOLD__" scaffoldScript

end Cateye.Viewer
