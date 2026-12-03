import PuddingDB.History
import PuddingDB.Wire
import Std.Async.TCP
import Std.Async.Timer
import Std.Sync.Semaphore

namespace PuddingDB.Socket
open Std Async Lean History

/-- Frames are a four-byte unsigned big-endian length followed by one UTF-8 JSON object. -/
def maxFrame := 16 * 1024 * 1024

private def receiveExactly (c : TCP.Socket.Client) (size : Nat) (timed : Bool) : Async ByteArray := do
  let mut bytes := ByteArray.empty
  let deadline := (← IO.monoMsNow) + 15000
  while bytes.size < size do
    let wanted := (min 65536 (size - bytes.size)).toUInt64
    let chunk ← if timed then do
        let remaining := deadline - (← IO.monoMsNow)
        if remaining == 0 then throw (IO.userError "Frame timeout")
        Selectable.one #[
          .case (c.recvSelector wanted) pure,
          .case (← Selector.sleep (.ofNat remaining)) (fun _ => pure none)]
      else c.recv? wanted
    let some chunk := chunk | throw (IO.userError "Incomplete frame")
    if chunk.isEmpty then throw (IO.userError "Incomplete frame")
    bytes := bytes ++ chunk
  return bytes

/-- The server limits how long a request can take to arrive. Clients wait as long as a query needs. -/
def readFrame (c : TCP.Socket.Client) (timed := true) : Async Json := do
  let header ← receiveExactly c 4 timed
  let n := header.foldl (init := 0) fun acc b => acc * 256 + b.toNat
  unless n > 0 && n ≤ maxFrame do throw (IO.userError "Invalid frame length")
  let some s := String.fromUTF8? (← receiveExactly c n timed) | throw (IO.userError "Expected UTF-8")
  let .ok json := Wire.parseJson s | throw (IO.userError "Expected JSON")
  return json

def writeFrame (c : TCP.Socket.Client) (j : Json) : Async Unit := do
  let data := j.compress.toUTF8
  let n := data.size
  unless n ≤ maxFrame do throw (IO.userError "Frame exceeds size limit")
  let header := ByteArray.mk (#[24, 16, 8, 0].map fun shift => (n >>> shift).toUInt8)
  c.sendAll #[header, data]

def call (port : UInt16) (request : Json) : IO Json := Async.block do
  let c ← TCP.Socket.Client.mk
  c.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  writeFrame c request
  readFrame c (timed := false)

def serve (port : UInt16) (handler : Json → IO Json) : IO Unit := Async.block do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 64
  let slots ← Semaphore.new 32
  -- A commit can wait a long time for the database's lock. It gives up its slot while it waits, so that
  -- reads never wait for writers. At most 8 commits run at once, and at most 64 wait. Any more are told to
  -- try again.
  let commits ← Semaphore.new 8
  let waiting ← IO.mkRef 0
  IO.println s!"Pudding DB listening on {← listener.getSockName}"
  (← IO.getStdout).flush
  repeat
    await (← slots.acquire)
    let client ← listener.accept
    background (prio := .dedicated) do
      let held ← IO.mkRef true
      try
        let request ← readFrame client
        let isCommit := (request.getObjValAs? String "op").toOption == some "commit"
        let reply ← if !isCommit then handler request else do
          let admitted ← waiting.modifyGet fun n => if n < 64 then (true, n + 1) else (false, n)
          if !admitted then pure (Json.mkObj [("error", "busy")]) else do
            held.set false
            slots.release
            try
              await (← commits.acquire)
              try handler request finally commits.release
            finally waiting.modify (· - 1)
        writeFrame client reply
      catch _ =>
        -- The parentheses keep the following `finally` attached to the outer `try`.
        (try writeFrame client (Json.mkObj [("error", "request_failed")]) catch _ => pure ())
      finally if ← held.get then slots.release

structure Checkout where
  id : String
  parent : Option String
  base : Option String
  author : String
  message : String
  changes : Array Change
  deriving ToJson, FromJson

structure Client where
  port : UInt16
  tokenFile : System.FilePath

def Client.request (c : Client) (fields : List (String × Json)) : IO Json := do
  let token := (← IO.FS.readFile c.tokenFile).trimAscii.toString
  call c.port (Json.mkObj (("token", toJson token) :: fields))

def Client.checkout (c : Client) : IO Checkout := do
  let j ← c.request [("op", "read")]
  if let .ok e := j.getObjValAs? String "error" then throw (IO.userError s!"Database checkout failed: {e}")
  IO.ofExcept (j.getObjValAs? Checkout "commit")

/-- The pointers of a scope in one version, in name order. -/
def Client.pointers (c : Client) (commit scope : String) : IO (Array (String × Repo.Target)) := do
  let j ← c.request [("op", "pointers"), ("commit", toJson commit), ("scope", toJson scope)]
  if let .ok e := j.getObjValAs? String "error" then throw (IO.userError s!"Database read failed: {e}")
  return (← IO.ofExcept (j.getObjValAs? (Array Named) "pointers")).map fun p => (p.name, p.target)

def Client.commit (c : Client) (tx : Transaction) : IO (Except String String) := do
  let j ← c.request [("op", "commit"), ("transaction", toJson tx)]
  if let .ok e := j.getObjValAs? String "error" then
    return .error s!"Database commit refused: {e} {(j.getObjVal? "detail").toOption.map Json.compress |>.getD ""}"
  return j.getObjValAs? String "id"

/-- Explicit configuration. A failed remote checkout must never fall back to a local write. -/
def configured : IO (Option Client) := do
  let some port ← IO.getEnv "PUDDING_DB_PORT" | return none
  let some n := port.toNat? | throw (IO.userError "Invalid PUDDING_DB_PORT")
  unless n > 0 && n ≤ 65535 do throw (IO.userError "Invalid PUDDING_DB_PORT")
  let some file ← IO.getEnv "PUDDING_DB_TOKEN_FILE" | throw (IO.userError "Set PUDDING_DB_TOKEN_FILE")
  return some ⟨n.toUInt16, file⟩

end PuddingDB.Socket
