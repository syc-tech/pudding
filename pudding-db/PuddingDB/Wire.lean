import Lean.Data.Json

namespace PuddingDB.Wire
open Lean

/-- Lean's JSON parser is recursive, so untrusted nesting must be bounded before parsing. -/
def maxDepth := 1024

private partial def depthOk (bytes : ByteArray) (i depth : Nat) (quoted escaped : Bool) : Bool :=
  if i ≥ bytes.size then true
  else
    let b := bytes[i]!
    if quoted then
      if escaped then depthOk bytes (i+1) depth true false
      else depthOk bytes (i+1) depth (b != 34) (b == 92)
    else if b == 34 then depthOk bytes (i+1) depth true false
    else if b == 91 || b == 123 then
      if depth ≥ maxDepth then false else depthOk bytes (i+1) (depth+1) false false
    else if b == 93 || b == 125 then depthOk bytes (i+1) (depth-1) false false
    else depthOk bytes (i+1) depth false false

def parseJson (text : String) : Except String Json := do
  unless depthOk text.toUTF8 0 0 false false do throw "JSON nesting limit exceeded"
  Json.parse text

end PuddingDB.Wire
