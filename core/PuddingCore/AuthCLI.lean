import PuddingCore.Auth

namespace Pudding.Auth

private def passwordInput : IO String := do
  let input ← IO.getStdin
  let tty ← input.isTty
  let setEcho := fun (arg : String) => do
    let p ← IO.Process.spawn { cmd := "stty", args := #[arg] }
    unless (← p.wait) == 0 do throw (IO.userError "Unable to set terminal echo")
  if tty then
    (← IO.getStderr).putStr "New password: "
    setEcho "-echo"
  try
    return (((← input.getLine).dropSuffix "\n").dropSuffix "\r").toString
  finally
    if tty then
      setEcho "echo"
      IO.eprintln ""

private def parseRole (name : String) : IO Role :=
  IO.ofExcept (Lean.fromJson? (Lean.Json.str name))

def manage (root : System.FilePath) (args : List String) : IO Unit := do
  match args with
  | ["list"] =>
    for user in ← users root do IO.println (Lean.toJson user).compress
  | ["add", name, role] =>
    discard <| addUser root name (← parseRole role) (← passwordInput)
  | ["password", name] => changeUser root name (.password (← passwordInput))
  | ["disable", name] => changeUser root name (.enabled false)
  | ["enable", name] => changeUser root name (.enabled true)
  | ["role", name, role] => changeUser root name (.role (← parseRole role))
  | _ => throw (IO.userError "usage: pudding user {add LOGIN ROLE | list | password LOGIN | disable LOGIN | enable LOGIN | role LOGIN ROLE}")

end Pudding.Auth
