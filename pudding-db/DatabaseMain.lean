import PuddingDB.Service

def main (args : List String) : IO Unit := do
  let [] := args | throw (IO.userError "usage: pudding-db (from the site directory)")
  let root ← IO.currentDir
  let raw := (← IO.getEnv "PUDDING_DB_LISTEN_PORT").getD "55432"
  let some port := raw.toNat? | throw (IO.userError "Invalid database port")
  unless port ≤ 65535 do throw (IO.userError "Invalid database port")
  PuddingDB.Socket.serve port.toUInt16 (PuddingDB.Service.handle root)
