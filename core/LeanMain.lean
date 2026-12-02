import PuddingCore.LeanFormat

/-- `pudding-lean PROJECT PATH` reads a Lean file from standard input and prints its tree and layout as
JSON. The server runs it as a separate process, so the memory of the file's imports is returned. -/
def main (args : List String) : IO Unit := do
  match args with
  | [project, path] => Pudding.LeanFormat.serveRead project path
  | _ => throw (IO.userError "usage: pudding-lean PROJECT PATH < FILE")
