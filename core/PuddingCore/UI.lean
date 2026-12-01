import PuddingCore.Render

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
