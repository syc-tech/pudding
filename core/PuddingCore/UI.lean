import PuddingCore.Render
import PuddingCore.EditorAssets
import PuddingCore.Base64

namespace Pudding.UI

/-- Clean up after an interrupted publish. Restore the old site if the new one was not installed. -/
private def recover (stage previous output : System.FilePath) : IO Unit := do
  if ← stage.pathExists then
    if (← previous.pathExists) && !(← output.pathExists) then IO.FS.rename previous output
    IO.FS.removeDirAll stage

/-- Publish the HTML view of a response. Only static assets come from the site directory. -/
def publish (root : System.FilePath) (response : API.SiteResponse) : IO Nat := do
  let stage := root / ".pudding-render"
  let generated := stage / "dist"
  let previous := stage / "previous"
  let output := root / "dist"
  let lock ← IO.FS.Handle.mk (root / ".pudding-render.lock") .append
  lock.lock
  try
    -- Only the lock owner can publish, so an existing stage was left by a crash.
    recover stage previous output
    IO.FS.createDir stage
    IO.FS.createDir generated
    for page in response.pages do
      let path := generated / (← IO.ofExcept (checkedRoute page.route))
      if let some parent := path.parent then IO.FS.createDirAll parent
      let file ← IO.FS.Handle.mk path .writeNew
      file.putStr (toHtml page)
    Render.copyStatic (root / "static") generated
    -- What published pages use to draw math and diagrams, so the site needs no network.
    let assets := generated / "_pudding"
    IO.FS.createDirAll (assets / "fonts")
    for (name, body) in EditorAssets.files do
      if ["katex.min.js", "katex.min.css", "page.js", "page.css", "penrose.js", "charts.js"].contains name then
        IO.FS.writeFile (assets / name) body
    for (name, body) in EditorAssets.fonts do IO.FS.writeBinFile (assets / "fonts" / name) (Base64.decode body)
    if ← output.pathExists then IO.FS.rename output previous
    try
      IO.FS.rename generated output
    catch err =>
      if ← previous.pathExists then IO.FS.rename previous output
      throw err
    if ← previous.pathExists then IO.FS.removeDirAll previous
    return response.pages.size
  finally
    try
      if (← stage.pathExists) && !(← previous.pathExists) then IO.FS.removeDirAll stage
    finally lock.unlock

end Pudding.UI
