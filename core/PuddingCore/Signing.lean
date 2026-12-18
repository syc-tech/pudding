import Lean.Data.Json
import Libcrypto.Sign
import Libcrypto.Hash
import Leancrypto.Codec.Base64
import Leancrypto.Codec.Hex
import PuddingDB.Sha256

/-! Signing keys, and signatures that name what they are for.

A key is an Ed25519 key. Its public half is written as OpenSSH writes it (`ssh-ed25519 AAAA…`), and the
hash of that text is the key's ID. A signature is an OpenSSH signature (`SSHSIG`, as `ssh-keygen -Y sign`
makes) over a message, in a namespace that says what the message is for, so a signature made for one
purpose is never accepted for another.

A signature is checked by writing it again: `verify` takes the 64 signature bytes out of the text, builds
the one text that this key, namespace and signature are written as, and accepts only if that is the text it
was given (`accepted_eq_written`). So each signature has one accepted form, and no parser is trusted.

Messages that are signed are JSON, in the one form `pack` gives them. -/

namespace Pudding.Signing
open Lean

/-! ### The form of a signed message -/

private def hex4 (n : Nat) : String :=
  String.ofList ([12, 8, 4, 0].map fun shift => Nat.digitChar ((n >>> shift) % 16))

/-- One character of a JSON string. Everything outside printable ASCII is escaped, so the text is ASCII. -/
def escapeChar (c : Char) : String :=
  if c == '"' then "\\\"" else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f"
  else if 32 ≤ c.toNat && c.toNat < 127 then c.toString
  else if c.toNat < 0x10000 then "\\u" ++ hex4 c.toNat
  else
    let n := c.toNat - 0x10000
    "\\u" ++ hex4 (0xd800 + n / 1024) ++ "\\u" ++ hex4 (0xdc00 + n % 1024)

def packString (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- JSON in its one signed form: keys in order, no spaces, ASCII only, whole numbers only. It is what
Python's `json.dumps(value, sort_keys=True, separators=(",", ":"))` writes. -/
partial def pack : Json → Except String String
  | .null => pure "null"
  | .bool b => pure (if b then "true" else "false")
  | .num n => if n.exponent == 0 then pure (toString n.mantissa) else throw "only whole numbers can be signed"
  | .str s => pure (packString s)
  | .arr items => do return "[" ++ ",".intercalate (← items.toList.mapM pack) ++ "]"
  | .obj fields => do
    let parts ← fields.toList.mapM fun (key, value) => do return packString key ++ ":" ++ (← pack value)
    return "{" ++ ",".intercalate parts ++ "}"

/-! ### Keys and signatures as bytes -/

def putU32 (out : ByteArray) (n : Nat) : ByteArray :=
  (((out.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8

/-- A run of bytes after its length, as SSH writes one. -/
def putBytes (out : ByteArray) (bytes : ByteArray) : ByteArray := putU32 out bytes.size ++ bytes

def keyType : ByteArray := "ssh-ed25519".toUTF8

/-- A public key as SSH writes it, from its 32 bytes. -/
def publicBlob (raw : ByteArray) : ByteArray := putBytes (putBytes .empty keyType) raw

/-- A public key as text: `ssh-ed25519 AAAA…`. -/
def publicText (raw : ByteArray) : String :=
  "ssh-ed25519 " ++ Leancrypto.Codec.Base64.encodeString (publicBlob raw)

/-- The 32 bytes of a public key, if `text` is exactly how that key is written. -/
def publicRaw? (text : String) : Option ByteArray :=
  match Leancrypto.Codec.Base64.decodeString (text.drop 12).toString with
  | none => none
  | some blob =>
    let raw := blob.extract 19 51
    if blob.size = 51 ∧ publicText raw = text then some raw else none

theorem publicRaw?_written {text : String} {raw : ByteArray} (h : publicRaw? text = some raw) :
    text = publicText raw := by
  unfold publicRaw? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i ok
      cases h
      exact ok.2.symm
    · cases h

def sha256Hex (bytes : ByteArray) : String := Leancrypto.Codec.Hex.encodeString (PuddingDB.Sha256.hash bytes)

/-- A key's ID: the hash of its public text. -/
def identityId (publicText : String) : String := sha256Hex publicText.toUTF8

def magic : ByteArray := "SSHSIG".toUTF8
def hashName : ByteArray := "sha512".toUTF8

/-- What the key signs: the namespace and the SHA-512 hash of the message. -/
def signedData (namespace_ : String) (hash : ByteArray) : ByteArray :=
  putBytes (putBytes (putBytes (putBytes magic namespace_.toUTF8) .empty) hashName) hash

/-- Everything in a signature before its 64 signature bytes. -/
def signaturePrefix (raw : ByteArray) (namespace_ : String) : ByteArray :=
  let head := putBytes (putBytes (putBytes (putBytes (putU32 magic 1) (publicBlob raw)) namespace_.toUTF8) .empty) hashName
  -- The signature is a run of bytes that holds the key type and then the 64 bytes.
  putU32 (putBytes (putU32 head (4 + keyType.size + 4 + 64)) keyType) 64

def signatureBlob (raw : ByteArray) (namespace_ : String) (signature : ByteArray) : ByteArray :=
  signaturePrefix raw namespace_ ++ signature

private def lines (chars : List Char) (width : Nat) : List String :=
  if _h : chars.length ≤ width ∨ width = 0 then [String.ofList chars]
  else String.ofList (chars.take width) :: lines (chars.drop width) width
termination_by chars.length
decreasing_by simp only [List.length_drop]; omega

/-- A signature as text, in lines of 70 characters between its first and last line. -/
def armor (blob : ByteArray) : String :=
  "-----BEGIN SSH SIGNATURE-----\n" ++
    "\n".intercalate (lines (Leancrypto.Codec.Base64.encodeString blob).toList 70) ++
    "\n-----END SSH SIGNATURE-----\n"

/-- How this key's signature of something in this namespace is written. -/
def written (raw : ByteArray) (namespace_ : String) (signature : ByteArray) : String :=
  armor (signatureBlob raw namespace_ signature)

/-- The 64 signature bytes in `text`, if `text` is exactly how this key's signature in this namespace is
written. -/
def signatureOf? (raw : ByteArray) (namespace_ : String) (text : String) : Option ByteArray :=
  let body := text.splitOn "\n" |>.filter fun line => !line.startsWith "-----"
  match Leancrypto.Codec.Base64.decodeString (String.join body) with
  | none => none
  | some blob =>
    let before := (signaturePrefix raw namespace_).size
    let signature := blob.extract before (before + 64)
    if blob.size = before + 64 ∧ written raw namespace_ signature = text then some signature else none

/-- Only the one written form of a signature is accepted. -/
theorem accepted_eq_written {raw : ByteArray} {namespace_ text : String} {signature : ByteArray}
    (h : signatureOf? raw namespace_ text = some signature) : text = written raw namespace_ signature := by
  unfold signatureOf? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i ok
      rw [← Option.some.inj h]
      exact ok.2.symm
    · exact absurd h (by simp)

/-! ### Making and checking signatures -/

/-- A private key: the 32 bytes an Ed25519 key is made from. -/
structure Secret where
  seed : ByteArray

def Secret.hex (s : Secret) : String := Leancrypto.Codec.Hex.encodeString s.seed

def Secret.ofHex? (text : String) : Option Secret := do
  let seed ← Leancrypto.Codec.Hex.decodeString text
  guard (seed.size == 32)
  return ⟨seed⟩

private def privateKey (s : Secret) : IO Libcrypto.Evp.PKey := do
  let some key ← Libcrypto.Evp.PKey.fromRawPrivateKey "ED25519" s.seed
    | throw (IO.userError "invalid signing key")
  return key

/-- The public half of a key, as its 32 bytes. -/
def Secret.publicRaw (s : Secret) : IO ByteArray := do
  -- An Ed25519 public key in this form is 12 fixed bytes and then the key.
  let spki ← (← privateKey s).toSpki
  unless spki.size == 44 do throw (IO.userError "unexpected public key form")
  return spki.extract 12 44

def Secret.publicText (s : Secret) : IO String := return Signing.publicText (← s.publicRaw)

def Secret.new : IO Secret := do
  let source ← IO.FS.Handle.mk "/dev/urandom" .read
  let seed ← source.read 32
  unless seed.size == 32 do throw (IO.userError "Insufficient OS randomness")
  return ⟨seed⟩

/-- Sign a message for one purpose. The same key, namespace and message always give the same text. -/
def sign (s : Secret) (namespace_ : String) (message : ByteArray) : IO String := do
  let hash ← Libcrypto.Hash.hash .sha512 message
  let signature ← Libcrypto.Sign.sign .ed25519 (← privateKey s) (signedData namespace_ hash)
  return written (← s.publicRaw) namespace_ signature

/-- Whether `text` is the signature of `message` in this namespace by the key written as `key`. -/
def verify (key namespace_ : String) (message : ByteArray) (text : String) : IO Bool := do
  let some raw := publicRaw? key | return false
  let some signature := signatureOf? raw namespace_ text | return false
  let some public_ ← Libcrypto.Evp.PKey.fromRawPublicKey "ED25519" raw | return false
  let hash ← Libcrypto.Hash.hash .sha512 message
  Libcrypto.Sign.verify .ed25519 public_ (signedData namespace_ hash) signature

end Pudding.Signing
