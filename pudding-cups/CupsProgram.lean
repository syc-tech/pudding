import CupTask
import PuddingCupsRuntime
import PuddingCore.Signing

open Pudding

@[extern "pudding_cups_box_run"] private opaque boxRun (mode : UInt32) : UInt32

private def readAll : IO ByteArray := do (← IO.getStdin).readBinToEnd

private def firstLine (bytes : ByteArray) : Option (String × ByteArray) := do
  let at_ ← bytes.data.findIdx? (· == 10)
  let line ← String.fromUTF8? (bytes.extract 0 at_)
  return (line, bytes.extract (at_ + 1) bytes.size)

/-- Key operations for the Python runtime. Keys and messages arrive on standard input, never as arguments,
so they are not visible to other processes. -/
private def keyRun : List String → IO UInt32
  | ["new"] => do
    let secret ← Signing.Secret.new
    IO.println secret.hex
    IO.println (← secret.publicText)
    return 0
  | ["public"] => do
    let some (seed, _) := firstLine (← readAll) | return 1
    let some secret := Signing.Secret.ofHex? seed | return 1
    IO.println (← secret.publicText)
    return 0
  | ["sign", namespace_] => do
    -- The key on the first line, and then the message.
    let some (seed, message) := firstLine (← readAll) | return 1
    let some secret := Signing.Secret.ofHex? seed | return 1
    IO.print (← Signing.sign secret namespace_ message)
    return 0
  | ["verify", namespace_, key] => do
    -- The length of the signature on the first line, then the signature, then the message.
    let some (size, rest) := firstLine (← readAll) | return 1
    let some size := size.toNat? | return 1
    unless size ≤ rest.size do return 1
    let some text := String.fromUTF8? (rest.extract 0 size) | return 1
    return if ← Signing.verify key namespace_ (rest.extract size rest.size) text then 0 else 1
  | ["pack"] => do
    let some text := String.fromUTF8? (← readAll) | return 1
    match Lean.Json.parse text >>= Signing.pack with
    | .ok packed => IO.print packed; return 0
    | .error e => IO.eprintln e; return 1
  | _ => return 1

/-- What every Pudding Cups program does: the Python runtime's requests for encryption and keys, or else the
runtime itself with `args`, after `first` if the program is for one command. -/
def cupsMain (first : List String) (args : List String) : IO UInt32 := do
  match args with
  | ["--internal-box", mode] =>
    let some n := mode.toNat? | return 1
    return boxRun n.toUInt32
  | "--internal-key" :: rest => keyRun rest
  | _ => runPuddingCups (first ++ args)
