import FormatHistory

/-- Write `FormatHistory` into a new database file, in this version's format. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: formatFixture NEW_FILE")
  if ← System.FilePath.pathExists path then throw (IO.userError s!"{path} already exists")
  let made ← FormatHistory.write path
  IO.println s!"Wrote {made.size} commits to {path}"
