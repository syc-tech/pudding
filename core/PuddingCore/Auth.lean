import PuddingCore.HostState
import Lean
import Jose.Jwt
import Libcrypto.Evp.Kdf
import Libcrypto.ConstantTime

namespace Pudding.Auth
open Lean
open Leancrypto.Codec.Base64Url

inductive Role where
  | reader | editor | admin
  deriving BEq, ToJson, FromJson

structure User where
  id : String
  login : String
  role : Role
  enabled : Bool := true
  deriving ToJson, FromJson

private structure Verifier where
  salt : String
  digest : String
  deriving ToJson, FromJson

private structure Account where
  user : User
  argon2idV1 : Verifier
  deriving ToJson, FromJson

private structure Session where
  id : String
  user : String
  expires : Int
  deriving ToJson, FromJson

/-- A group of users with its own namespace for published pages. Owners manage the members. -/
structure Group where
  name : String
  owners : Array String
  members : Array String
  deriving ToJson, FromJson, Inhabited

private structure State where
  accounts : Array Account := #[]
  groups : Array Group := #[]
  sessions : Array Session := #[]
  failures : Array Int := #[]
  registrations : Array Int := #[]
  deriving ToJson, FromJson

private def dir (root : System.FilePath) := root / ".pudding" / "auth"
private def statePath (root : System.FilePath) := dir root / "accounts.json"

private def load (root : System.FilePath) : IO State := do
  let path := statePath root
  unless ← path.pathExists do return {}
  let text ← IO.FS.readFile path
  let .ok (.obj fields) := Lean.Json.parse text | throw (IO.userError "Invalid host account store")
  -- Account files written before self-registration have no enrollment window.
  let fields := if fields.contains "registrations" then fields else fields.insert "registrations" (.arr #[])
  -- Account files written before groups have none.
  let fields := if fields.contains "groups" then fields else fields.insert "groups" (.arr #[])
  let .ok state := fromJson? (Lean.Json.obj fields) | throw (IO.userError "Invalid host account store")
  return state

private def randomBytes (count : Nat) : IO ByteArray := do
  let source ← IO.FS.Handle.mk "/dev/urandom" .read
  let bytes ← source.read count.toUSize
  unless bytes.size == count do throw (IO.userError "Insufficient OS randomness")
  return bytes

/-- Callers hold the exclusive site lock, so an existing staging file was left by a crash. -/
private def saveFile (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let temp := path.addExtension "writing"
  if ← temp.pathExists then IO.FS.removeFile temp
  let h ← IO.FS.Handle.mk temp .writeNew
  try
    IO.Prim.setAccessRights temp 0o600
    h.write bytes
    h.flush
    IO.FS.rename temp path
  catch e =>
    IO.FS.removeFile temp
    throw e

private def save (root : System.FilePath) (s : State) :=
  saveFile (statePath root) (toJson s).compress.toUTF8

private def derive (password : String) (salt : ByteArray) : IO ByteArray := do
  let kdf ← Libcrypto.Evp.Kdf.fetch "ARGON2ID"
  kdf.derive 32 #[⟨"pass", .octets password.toUTF8⟩, ⟨"salt", .octets salt⟩,
    ⟨"memcost", .uint 65536⟩, ⟨"iter", .uint 3⟩, ⟨"lanes", .uint 1⟩, ⟨"version", .uint 19⟩]

private def validPassword (password : String) :=
  password.length ≥ 15 && password.utf8ByteSize ≤ 1024

private def passwordRule := "Use a password of at least 15 characters and at most 1024 UTF-8 bytes."

private def newVerifier (password : String) : IO Verifier := do
  unless validPassword password do throw (IO.userError passwordRule)
  let salt ← randomBytes 16
  return ⟨encodeString salt, encodeString (← derive password salt)⟩

def users (root : System.FilePath) : IO (Array User) := do return (← load root).accounts.map (·.user)

inductive RegistrationError where
  | invalidLogin | invalidPassword | duplicate | throttled
  deriving BEq

def RegistrationError.message : RegistrationError → String
  | .invalidLogin => "Use a login with 1–64 ASCII letters, digits, hyphens or underscores."
  | .invalidPassword => passwordRule
  | .duplicate => "That login is unavailable."
  | .throttled => "Too many registrations. Try again in a minute."

/-- Names that are paths of the site itself, so no user, group or global page may take them. -/
def reservedNames : List String :=
  ["account", "accounts", "api", "editor", "_pudding", "static", "assets", "admin", "groups", "group", "users",
   "user", "login", "logout", "register", "settings", "notes", "index", "dist", "help", "about-pudding"]

def validName (name : String) : Bool :=
  !name.isEmpty && name.length ≤ 64 && name.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-' || c == '_') &&
    !reservedNames.contains name

private def validateNew (s : State) (name password : String) : Except RegistrationError String := do
  let login := name.toLower
  unless validName login do throw .invalidLogin
  unless validPassword password do throw .invalidPassword
  -- Users and groups share one set of names, which are their namespaces.
  if s.accounts.any (·.user.login == login) || s.groups.any (·.name == login) then throw .duplicate
  return login

private def createAccount (root : System.FilePath) (s : State) (login : String) (role : Role)
    (password : String) : IO User := do
  let verifier ← newVerifier password
  IO.FS.createDirAll (dir root)
  IO.Prim.setAccessRights (dir root) 0o700
  let keyFile := dir root / "signing.key"
  unless ← keyFile.pathExists do
    unless s.accounts.isEmpty do throw (IO.userError "Missing JWT signing key")
    saveFile keyFile (← randomBytes 32)
  let u : User := ⟨encodeString (← randomBytes 16), login, role, true⟩
  save root { s with accounts := s.accounts.push ⟨u, verifier⟩ }
  return u

private def addLocked (root : System.FilePath) (name : String) (role : Role) (password : String) : IO User := do
  let s ← load root
  let login ← IO.ofExcept ((validateNew s name password).mapError RegistrationError.message)
  createAccount root s login role password

/-- Public enrollment has no role parameter. Validate and reserve the login under the host writer lock. -/
def register (root : System.FilePath) (name password : String) : IO (Except RegistrationError User) :=
  withSiteWriter root do
    let s ← load root
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    let recent := s.registrations.filter (· > now - 60)
    if recent.size ≥ 5 then return .error .throttled
    match validateNew s name password with
    | .error e => return .error e
    | .ok login =>
      return .ok (← createAccount root { s with registrations := recent.push now } login .reader password)

def addUser (root : System.FilePath) (name : String) (role : Role) (password : String) : IO User :=
  withSiteWriter root (addLocked root name role password)

inductive Change where
  | password (secret : String)
  | enabled (enable : Bool)
  | role (value : Role)

private def changeLocked (root : System.FilePath) (login : String) (change : Change) : IO Unit := do
  let s ← load root
  let some idx := s.accounts.findIdx? (·.user.login == login.toLower) | throw (IO.userError "Unknown login")
  let some account := s.accounts[idx]? | throw (IO.userError "Unknown login")
  let updated ← match change with
    | .password p => do pure { account with argon2idV1 := ← newVerifier p }
    | .enabled b => pure { account with user.enabled := b }
    | .role r => pure { account with user.role := r }
  save root { s with accounts := s.accounts.setIfInBounds idx updated,
                     sessions := s.sessions.filter (·.user != account.user.id) }

def changeUser (root : System.FilePath) (login : String) (change : Change) : IO Unit :=
  withSiteWriter root (changeLocked root login change)

private def policy : Jose.Policy :=
  { algs := #[.hs256], issuer := "pudding-host", audience := #["pudding-api"], typ := some "at+jwt" }

private def key (root : System.FilePath) : IO ByteArray := do
  let k ← IO.FS.readBinFile (dir root / "signing.key")
  unless k.size == 32 do throw (IO.userError "Invalid JWT signing key")
  return k

inductive LoginResult where
  | denied | throttled
  | success (user : User) (token : String)

def login (root : System.FilePath) (name password : String) : IO LoginResult := do
  unless ← (statePath root).pathExists do return .denied
  if password.utf8ByteSize > 1024 || name.utf8ByteSize > 64 then return .denied
  withSiteWriter root do
    let s ← load root
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    let failures := s.failures.filter (· > now - 60)
    if failures.size ≥ 20 then return .throttled
    let account := s.accounts.find? (·.user.login == name.toLower)
    let verifier := account.map (·.argon2idV1)
    let salt := verifier.bind (decodeString ·.salt)
    let expected := verifier.bind (decodeString ·.digest)
    let candidate ← derive password (salt.getD (ByteArray.mk (Array.replicate 16 0)))
    let validHash := Libcrypto.constantTimeEq candidate (expected.getD (ByteArray.mk (Array.replicate 32 0)))
    if !validHash || !account.any (·.user.enabled) then
      save root { s with failures := failures.push now }
      return .denied
    let some a := account | return .denied
    let sid := encodeString (← randomBytes 24)
    let expires := now + 600
    let payload := Lean.Json.mkObj [("iss", "pudding-host"), ("aud", "pudding-api"),
      ("sub", toJson a.user.id), ("jti", toJson sid), ("iat", toJson now), ("exp", toJson expires)]
    let .ok token := Jose.Pure.token .hs256 (.oct (← key root))
        "{\"alg\":\"HS256\",\"typ\":\"at+jwt\"}" payload.compress | throw (IO.userError "JWT signing failed")
    let sessions := s.sessions.filter (·.expires > now)
    save root { s with failures, sessions := sessions.push ⟨sid, a.user.id, expires⟩ }
    return .success a.user token

structure Principal where
  private mk ::
  user : User
  private session : String

def authenticate (root : System.FilePath) (token : String) : IO (Option Principal) := do
  if token.isEmpty || token.utf8ByteSize > 4096 || !(← (statePath root).pathExists) then return none
  let keys := Jose.Pure.keySet (.ofKeys #[⟨.oct (← key root), none, some .hs256⟩])
  let now ← Std.Time.Timestamp.now
  let .ok claims := Jose.Pure.jwt policy keys token now | return none
  let s ← load root
  return do
    let sub ← claims.subject
    let sid ← claims.id
    let session ← s.sessions.find? (fun v => v.id == sid && v.user == sub)
    guard (session.expires > now.toSecondsSinceUnixEpoch.toInt)
    let account ← s.accounts.find? (fun a => a.user.id == sub && a.user.enabled)
    return ⟨account.user, sid⟩

def logout (root : System.FilePath) (p : Principal) : IO Unit := withSiteWriter root do
  let s ← load root
  save root { s with sessions := s.sessions.filter (·.id != p.session) }

def Principal.canEdit (p : Principal) := p.user.role != .reader

/-! ### Groups and namespaces -/

def groups (root : System.FilePath) : IO (Array Group) := return (← load root).groups

def loginOf (root : System.FilePath) (id : String) : IO String := do
  return (((← load root).accounts.find? (·.user.id == id)).map (·.user.login)).getD "?"

/-- Create a group owned by its creator. -/
def createGroup (root : System.FilePath) (p : Principal) (name : String) : IO (Except String Group) :=
  withSiteWriter root do
    let s ← load root
    let name := name.toLower
    unless validName name do return .error "Use a name with 1–64 lowercase letters, digits, hyphens or underscores."
    if s.accounts.any (·.user.login == name) || s.groups.any (·.name == name) then return .error "That name is taken."
    let g : Group := ⟨name, #[p.user.id], #[p.user.id]⟩
    save root { s with groups := s.groups.push g }
    return .ok g

inductive GroupChange where
  | add (login : String) | remove (login : String) | owner (login : String)

/-- Change a group's members. Only its owners, or an administrator, may. -/
def changeGroup (root : System.FilePath) (p : Principal) (name : String) (change : GroupChange) : IO (Except String Group) :=
  withSiteWriter root do
    let s ← load root
    let some i := s.groups.findIdx? (·.name == name) | return .error "There is no such group."
    let g := s.groups[i]!
    unless g.owners.contains p.user.id || p.user.role == .admin do return .error "Only the group's owners can change it."
    let find := fun (login : String) => (s.accounts.find? (·.user.login == login.toLower)).map (·.user.id)
    let g ← match change with
      | .add login =>
        let some id := find login | return .error s!"There is no user {login}."
        pure (if g.members.contains id then g else { g with members := g.members.push id })
      | .remove login =>
        let some id := find login | return .error s!"There is no user {login}."
        if g.owners == #[id] then return .error "A group needs an owner. Make someone else an owner first."
        pure { g with members := g.members.filter (· != id), owners := g.owners.filter (· != id) }
      | .owner login =>
        let some id := find login | return .error s!"There is no user {login}."
        unless g.members.contains id do return .error s!"{login} is not a member."
        pure (if g.owners.contains id then g else { g with owners := g.owners.push id })
    save root { s with groups := s.groups.set! i g }
    return .ok g

/-- The namespaces a user may publish into: their own, their groups', and the global one for administrators,
which is the empty name. -/
def namespaces (root : System.FilePath) (user : User) : IO (Array String) := do
  let s ← load root
  let mine := #[user.login] ++ (s.groups.filter (·.members.contains user.id)).map (·.name)
  return if user.role == .admin then mine.push "" else mine

def canPublish (root : System.FilePath) (userId space : String) : IO Bool := do
  let s ← load root
  let some a := s.accounts.find? (·.user.id == userId) | return false
  unless a.user.enabled do return false
  return (← namespaces root a.user).contains space

/-- Whether a user may open a notebook. A notebook named `SPACE/NAME` belongs to a user's or group's
namespace, and only that user, the group's members and administrators may open it. Any other notebook is
the whole site's. -/
def canOpen (root : System.FilePath) (userId notebook : String) : IO Bool := do
  let s ← load root
  let some a := s.accounts.find? (·.user.id == userId) | return false
  unless a.user.enabled do return false
  match notebook.splitOn "/" with
  | [_] => return true
  | [space, _] => return a.user.role == .admin || (← namespaces root a.user).contains space
  | _ => return false

/-- Exchange a valid token for a new one that lasts another ten minutes. The old one stops working, so a
client that keeps refreshing stays signed in without its password. -/
def refresh (root : System.FilePath) (p : Principal) : IO (Option String) := withSiteWriter root do
  let s ← load root
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  unless s.sessions.any (fun v => v.id == p.session && v.expires > now) do return none
  unless s.accounts.any (fun a => a.user.id == p.user.id && a.user.enabled) do return none
  let sid := encodeString (← randomBytes 24)
  let expires := now + 600
  let payload := Lean.Json.mkObj [("iss", "pudding-host"), ("aud", "pudding-api"),
    ("sub", toJson p.user.id), ("jti", toJson sid), ("iat", toJson now), ("exp", toJson expires)]
  let .ok token := Jose.Pure.token .hs256 (.oct (← key root))
      "{\"alg\":\"HS256\",\"typ\":\"at+jwt\"}" payload.compress | throw (IO.userError "JWT signing failed")
  let sessions := s.sessions.filter (fun v => v.expires > now && v.id != p.session)
  save root { s with sessions := sessions.push ⟨sid, p.user.id, expires⟩ }
  return some token

inductive Administration where
  | list
  | add (login : String) (role : Role) (password : String)
  | update (login : String) (change : Change)

inductive AdminResult where
  | unauthorized | forbidden | invalid
  | ok (users : Array User)

/-- Recheck session and current administrator role under the same lock as the account update. -/
def administer (root : System.FilePath) (token : String) (cmd : Administration) : IO AdminResult :=
  withSiteWriter root do
    let some actor ← authenticate root token | return .unauthorized
    unless actor.user.role == .admin do return .forbidden
    try
      match cmd with
      | .list => pure ()
      | .add name role password => discard <| addLocked root name role password
      | .update name change => changeLocked root name change
    catch e =>
      if e matches .userError _ then return .invalid else throw e
    return .ok (← users root)

end Pudding.Auth
