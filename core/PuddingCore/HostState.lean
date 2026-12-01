namespace Pudding

/-- Keep account mutations exclusive while authorized transactions can share a read lock. -/
def withAccountLock (root : System.FilePath) (exclusive : Bool) (action : IO α) : IO α := do
  let dir := root / ".pudding"
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / "site-writer.lock") .append
  lock.lock exclusive
  try action finally lock.unlock

def withSiteWriter (root : System.FilePath) (action : IO α) := withAccountLock root true action

end Pudding
