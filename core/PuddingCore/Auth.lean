import PuddingCore.Accounts
import Lean
import Jose.Jwt
import Libcrypto.Evp.Kdf
import Libcrypto.ConstantTime

namespace Pudding.Auth
open Lean
open Leancrypto.Codec.Base64Url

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

/-- A role, with its article. -/
private def roleName : Role → String
  | .reader => "a reader" | .editor => "an editor" | .admin => "an administrator"

private def createAccount (root : System.FilePath) (s : State) (login : String) (role : Role)
    (password : String) (author : String) : IO User := do
  let verifier ← newVerifier password
  IO.FS.createDirAll (dir root)
  IO.Prim.setAccessRights (dir root) 0o700
  let keyFile := dir root / "signing.key"
  unless ← keyFile.pathExists do
    unless s.accounts.isEmpty do throw (IO.userError "Missing JWT signing key")
    saveFile keyFile (← randomBytes 32)
  let u : User := ⟨encodeString (← randomBytes 16), login, role, true⟩
  save root { s with accounts := s.accounts.push ⟨u, verifier⟩ } (if author.isEmpty then login else author)
    s!"Added {login} as {roleName role}"
  return u

private def addLocked (root : System.FilePath) (name : String) (role : Role) (password : String)
    (author : String) : IO User := do
  let s ← load root
  let login ← IO.ofExcept ((validateNew s name password).mapError RegistrationError.message)
  createAccount root s login role password author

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
      return .ok (← createAccount root { s with registrations := recent.push now } login .reader password "")

/-- Add an account. `author` is who did, for the accounts' history: the command line by default. -/
def addUser (root : System.FilePath) (name : String) (role : Role) (password : String)
    (author := "local:user") : IO User :=
  withSiteWriter root (addLocked root name role password author)

inductive Change where
  | password (secret : String)
  | enabled (enable : Bool)
  | role (value : Role)

private def changeLocked (root : System.FilePath) (login : String) (change : Change) (author : String) : IO Unit := do
  let s ← load root
  let some idx := s.accounts.findIdx? (·.user.login == login.toLower) | throw (IO.userError "Unknown login")
  let some account := s.accounts[idx]? | throw (IO.userError "Unknown login")
  let updated ← match change with
    | .password p => do pure { account with argon2idV1 := ← newVerifier p }
    | .enabled b => pure { account with user.enabled := b }
    | .role r => pure { account with user.role := r }
  let what := match change with
    | .password _ => s!"Changed {account.user.login}'s password"
    | .enabled true => s!"Enabled {account.user.login}"
    | .enabled false => s!"Disabled {account.user.login}"
    | .role r => s!"Made {account.user.login} {roleName r}"
  save root { s with accounts := s.accounts.setIfInBounds idx updated,
                     sessions := s.sessions.filter (·.user != account.user.id) } author (what ++ ", which signed them out")

def changeUser (root : System.FilePath) (login : String) (change : Change) (author := "local:user") : IO Unit :=
  withSiteWriter root (changeLocked root login change author)

private def key (root : System.FilePath) : IO ByteArray := do
  let k ← IO.FS.readBinFile (dir root / "signing.key")
  unless k.size == 32 do throw (IO.userError "Invalid JWT signing key")
  return k

/-- Tokens for the site say `pudding-api`. Grants say `pudding-db`, so the site refuses them: a grant's
limits are kept only at the database socket. -/
private def policy (database : Bool) : Jose.Policy :=
  if database then { algs := #[.hs256], issuer := "pudding-host", typ := some "at+jwt", audience := #["pudding-api", "pudding-db"] }
  else { algs := #[.hs256], issuer := "pudding-host", typ := some "at+jwt", audience := #["pudding-api"] }

private def sign (root : System.FilePath) (audience user sid : String) (now expires : Int) : IO String := do
  let payload := Lean.Json.mkObj [("iss", "pudding-host"), ("aud", audience),
    ("sub", toJson user), ("jti", toJson sid), ("iat", toJson now), ("exp", toJson expires)]
  let .ok token := Jose.Pure.token .hs256 (.oct (← key root))
      "{\"alg\":\"HS256\",\"typ\":\"at+jwt\"}" payload.compress | throw (IO.userError "JWT signing failed")
  return token

inductive LoginResult where
  | denied | throttled
  | success (user : User) (token : String)

def login (root : System.FilePath) (name password : String) : IO LoginResult := do
  unless (← (accountsPath root).pathExists) || (← (legacyPath root).pathExists) do return .denied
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
      -- The name is at most 64 bytes, and recorded as it was typed.
      save root { s with failures := failures.push now } name s!"A sign-in as {name} failed"
      return .denied
    let some a := account | return .denied
    let sid := encodeString (← randomBytes 24)
    let expires := now + 600
    let token ← sign root "pudding-api" a.user.id sid now expires
    let sessions := s.sessions.filter (·.expires > now)
    save root { s with failures, sessions := sessions.push ⟨sessionKey sid, a.user.id, expires⟩ } a.user.login
      s!"{a.user.login} signed in"
    return .success a.user token

structure Principal where
  private mk ::
  user : User
  private session : String
  /-- What is left of the account's rights, if the token is a grant. -/
  limits : Limits := {}

/-- The account and session of a token. Grants are accepted only with `database`, for the database
socket, which keeps their limits. -/
def authenticate (root : System.FilePath) (token : String) (database := false) : IO (Option Principal) := do
  if token.isEmpty || token.utf8ByteSize > 4096 || !(← (accountsPath root).pathExists) then return none
  let keys := Jose.Pure.keySet (.ofKeys #[⟨.oct (← key root), none, some .hs256⟩])
  let now ← Std.Time.Timestamp.now
  let .ok claims := Jose.Pure.jwt (policy database) keys token now | return none
  let s ← load root
  return do
    let sub ← claims.subject
    let sid ← claims.id
    let session ← s.sessions.find? (fun v => v.id == sessionKey sid && v.user == sub)
    guard (session.expires > now.toSecondsSinceUnixEpoch.toInt)
    let account ← s.accounts.find? (fun a => a.user.id == sub && a.user.enabled)
    -- A grant's token says so, and must have its limits; any other token must not.
    let grant := s.grants.find? (·.id == sessionKey sid)
    guard (claims.audience.any (·.contains "pudding-db") == grant.isSome)
    return ⟨account.user, sid, (grant.map (·.limits)).getD {}⟩

def logout (root : System.FilePath) (p : Principal) : IO Unit := withSiteWriter root do
  let s ← load root
  save root { s with sessions := s.sessions.filter (·.id != sessionKey p.session) } p.user.login
    s!"{p.user.login} signed out"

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
    save root { s with groups := s.groups.push g } p.user.login s!"{p.user.login} made the group {name}"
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
    let what := match change with
      | .add login => s!"{p.user.login} added {login.toLower} to {name}"
      | .remove login => s!"{p.user.login} removed {login.toLower} from {name}"
      | .owner login => s!"{p.user.login} made {login.toLower} an owner of {name}"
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
    save root { s with groups := s.groups.set! i g } p.user.login what
    return .ok g

def namespaces (root : System.FilePath) (user : User) : IO (Array String) := return (← load root).namespaces user

/-- For showing or hiding a notebook. Changing one needs a `Write` permission. -/
def canOpen (root : System.FilePath) (userId notebook : String) : IO Bool :=
  return (← load root).mayOpen userId notebook

/-- Exchange a valid token for a new one that lasts another ten minutes. The old one stops working, so a
client that keeps refreshing stays signed in without its password. -/
def refresh (root : System.FilePath) (p : Principal) : IO (Option String) := withSiteWriter root do
  let s ← load root
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  unless s.sessions.any (fun v => v.id == sessionKey p.session && v.expires > now) do return none
  unless s.accounts.any (fun a => a.user.id == p.user.id && a.user.enabled) do return none
  -- A grant lasts as long as it was made for; only a session is renewed.
  if s.grants.any (·.id == sessionKey p.session) then return none
  let sid := encodeString (← randomBytes 24)
  let expires := now + 600
  let token ← sign root "pudding-api" p.user.id sid now expires
  let sessions := s.sessions.filter (fun v => v.expires > now && v.id != sessionKey p.session)
  save root { s with sessions := sessions.push ⟨sessionKey sid, p.user.id, expires⟩ } p.user.login
    s!"{p.user.login} stayed signed in"
  return some token

/-- The longest a grant may last: thirty days. -/
def longestGrant : Nat := 30 * 24 * 3600

private def describe (limit : Option (Array String)) : String :=
  match limit with
  | none => "all"
  | some xs => if xs.isEmpty then "none" else ", ".intercalate xs.toList

/-- A token for the database socket that can do only what `limits` leaves, and no more than the token it
was asked for with: a program can be given exactly what it needs. It lasts `seconds`, at most
`longestGrant`, unless the account changes or the grant is revoked. -/
def grant (root : System.FilePath) (p : Principal) (limits : Limits) (seconds : Nat) : IO (Option String) :=
  withSiteWriter root do
    let s ← load root
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    unless s.sessions.any (fun v => v.id == sessionKey p.session && v.expires > now) do return none
    unless s.accounts.any (fun a => a.user.id == p.user.id && a.user.enabled) do return none
    let limits := p.limits.narrow limits
    -- A grant made from a grant ends with it.
    let parent := if s.grants.any (·.id == sessionKey p.session) then sessionKey p.session else ""
    let sid := encodeString (← randomBytes 24)
    let expires := now + (min seconds longestGrant : Nat)
    let token ← sign root "pudding-db" p.user.id sid now expires
    let sessions := s.sessions.filter (·.expires > now)
    save root { s with sessions := sessions.push ⟨sessionKey sid, p.user.id, expires⟩,
                       grants := s.grants.push ⟨sessionKey sid, limits, parent⟩ } p.user.login
      s!"{p.user.login} made a grant for {min seconds longestGrant} seconds that reads {describe limits.read}, writes {describe limits.write} and asks for {describe limits.ops}"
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
      | .add name role password => discard <| addLocked root name role password actor.user.login
      | .update name change => changeLocked root name change actor.user.login
    catch e =>
      if e matches .userError _ then return .invalid else throw e
    return .ok (← users root)

end Pudding.Auth
