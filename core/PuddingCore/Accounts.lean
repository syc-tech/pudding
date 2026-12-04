import PuddingCore.HostState
import PuddingDB.History
import Lean

/-! The site's accounts and groups, and the permissions they give. This module needs no cryptography, so
the rest of Pudding can take permissions without depending on how people sign in (`PuddingCore.Auth`).

The accounts are a database of their own, `.pudding/auth/accounts.pudding`, apart from the site's. Every
change to them is a commit whose author and message say what happened, such as a sign-in, a failed one, or
someone joining a group, so its history is the record of who did what. It keeps no secrets: a session is
kept as the hash of its ID, and password verifiers are in `verifiers.json` beside it, which is overwritten
when one changes and so keeps no old ones. The rest of Pudding reads the accounts only as they are now,
through `Current` (below). -/

namespace Pudding.Auth
open Lean PuddingDB PuddingDB.Log PuddingDB.Repo

inductive Role where
  | reader | editor | admin
  deriving BEq, ToJson, FromJson, Encode, Decode

structure User where
  id : String
  login : String
  role : Role
  enabled : Bool := true
  deriving BEq, ToJson, FromJson, Encode, Decode

structure Verifier where
  salt : String
  digest : String
  deriving BEq, ToJson, FromJson

structure Account where
  user : User
  argon2idV1 : Verifier
  deriving ToJson, FromJson

/-- A signed-in session. `id` is the hash of the ID in the session's token (`sessionKey`). -/
structure Session where
  id : String
  user : String
  expires : Int
  deriving BEq, ToJson, FromJson, Encode, Decode

/-- What is kept of a session's ID: its SHA-256 hash, so that the accounts' history holds nothing that
would let someone use a session. -/
def sessionKey (id : String) : String := History.hexId (Merkle.sha256 id.toUTF8)

/-- A group of users with its own namespace for published pages. Owners manage the members. -/
structure Group where
  name : String
  owners : Array String
  members : Array String
  deriving BEq, ToJson, FromJson, Inhabited, Encode, Decode

/-- What a grant leaves of its user's rights at the database socket: the scopes it may read and write, and
the operations it may ask for. `none` leaves all of them. A grant never adds to what the account may do. -/
structure Limits where
  read : Option (Array String) := none
  write : Option (Array String) := none
  ops : Option (Array String) := none
  deriving BEq, Inhabited, ToJson, FromJson, Encode, Decode

/-- Whether a limit allows something. -/
def Limits.allows (limit : Option (Array String)) (x : String) : Bool := limit.all (·.contains x)

private def meet : Option (Array String) → Option (Array String) → Option (Array String)
  | none, b => b
  | a, none => a
  | some a, some b => some (a.filter b.contains)

/-- What is left after both limits: a grant made from a grant is narrower than both. -/
def Limits.narrow (outer inner : Limits) : Limits :=
  ⟨meet outer.read inner.read, meet outer.write inner.write, meet outer.ops inner.ops⟩

/-- The limits of the session whose key is `id`, which is a grant. A grant made from another grant has that
grant's key as `parent`, and ends when it does. -/
structure Grant where
  id : String
  limits : Limits
  parent : String := ""
  deriving BEq, ToJson, FromJson, Encode, Decode

/-- The grants that still hold: each has its session, and its parent, if it has one, still holds. -/
partial def liveGrants (sessions : Array Session) (grants : Array Grant) : Array Grant :=
  let next := grants.filter fun g =>
    sessions.any (·.id == g.id) && (g.parent.isEmpty || grants.any (·.id == g.parent))
  if next.size == grants.size then grants else liveGrants sessions next


structure State where
  accounts : Array Account := #[]
  groups : Array Group := #[]
  sessions : Array Session := #[]
  grants : Array Grant := #[]
  failures : Array Int := #[]
  registrations : Array Int := #[]
  deriving ToJson, FromJson

/-- The sessions and grants that still hold. A session that was a grant ends with it, so it can never be
taken for an ordinary session with all of its account's rights. -/
def State.prune (s : Pudding.Auth.State) : Pudding.Auth.State :=
  let live := liveGrants s.sessions s.grants
  { s with grants := live,
           sessions := s.sessions.filter fun v => !s.grants.any (·.id == v.id) || live.any (·.id == v.id) }

def dir (root : System.FilePath) := root / ".pudding" / "auth"
def accountsPath (root : System.FilePath) := dir root / "accounts.pudding"
def verifiersPath (root : System.FilePath) := dir root / "verifiers.json"
/-- Where accounts were kept before they had a database. `pudding migrate` moves them. -/
def legacyPath (root : System.FilePath) := dir root / "accounts.json"

def randomBytes (count : Nat) : IO ByteArray := do
  let source ← IO.FS.Handle.mk "/dev/urandom" .read
  let bytes ← source.read count.toUSize
  unless bytes.size == count do throw (IO.userError "Insufficient OS randomness")
  return bytes

/-- Callers hold the exclusive site lock, so an existing staging file was left by a crash. -/
def saveFile (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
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

/-! ### The accounts database -/

def usersScope := "users"
def groupsScope := "groups"
def sessionsScope := "sessions"
def limitsScope := "limits"
def grantsScope := "grants"

private def decodeAll [Decode α] (what : String) (pointers : Array (String × Repo.Target)) : IO (Array α) :=
  pointers.mapM fun (name, t) => match (decode t.value : Except String α) with
    | .ok x => pure x
    | .error e => throw (IO.userError s!"damaged accounts: {what} {name}: {e}")

/-- A password verifier, with the ID of its account. -/
private structure Keyed where
  id : String
  verifier : Verifier
  deriving ToJson, FromJson

private def readVerifiers (root : System.FilePath) : IO (Std.HashMap String Verifier) := do
  let path := verifiersPath root
  unless ← path.pathExists do return {}
  let .ok (list : Array Keyed) := Lean.Json.parse (← IO.FS.readFile path) >>= fromJson?
    | throw (IO.userError s!"{path} is damaged")
  return Std.HashMap.ofList (list.map fun k => (k.id, k.verifier)).toList

/-- The accounts as they are now. -/
def load (root : System.FilePath) : IO State := do
  let path := accountsPath root
  unless ← path.pathExists do
    if ← (legacyPath root).pathExists then
      throw (IO.userError s!"{legacyPath root} keeps the accounts in an older way. Run `pudding migrate` to move them into their own database.")
    return {}
  let log ← Log.open path
  let some commit ← Repo.head? log | return {}
  let verifiers ← readVerifiers root
  let users : Array User ← decodeAll "user" (← Repo.pointers log commit usersScope)
  let limit := fun (name : String) => do
    let some t ← Repo.pointer? log commit limitsScope name | return #[]
    match (decode t.value : Except String (Array Int)) with
    | .ok xs => pure xs
    | .error e => throw (IO.userError s!"damaged accounts: {name}: {e}")
  return {
    -- An account without a verifier cannot sign in: no password derives to an empty digest.
    accounts := users.map fun u => ⟨u, (verifiers.get? u.id).getD ⟨"", ""⟩⟩
    groups := ← decodeAll "group" (← Repo.pointers log commit groupsScope)
    sessions := ← decodeAll "session" (← Repo.pointers log commit sessionsScope)
    grants := ← decodeAll "grant" (← Repo.pointers log commit grantsScope)
    failures := ← limit "failures"
    registrations := ← limit "registrations" }

/-- The moves that make a scope hold exactly `next`, given what it holds now. -/
private def movesTo (scope : String) (now : Array (String × Repo.Target)) (next : Array (String × Value)) :
    Array Move := Id.run do
  let old := Std.HashMap.ofList now.toList
  let new := Std.HashMap.ofList next.toList
  let mut moves := #[]
  for (name, value) in next do
    unless (old.get? name).map (·.value) == some value do moves := moves.push ⟨scope, name, some { value }⟩
  for (name, _) in now do
    unless new.contains name do moves := moves.push ⟨scope, name, none⟩
  return moves

/-- Record a change to the accounts, as one commit by `author` that says `what` happened. Verifiers are
written first, so a new password works as soon as anything records it. The caller holds the exclusive site
lock. -/
def save (root : System.FilePath) (s : State) (author what : String) : IO Unit := do
  let s := Pudding.Auth.State.prune s
  IO.FS.createDirAll (dir root)
  IO.Prim.setAccessRights (dir root) 0o700
  let verifiers := Std.HashMap.ofList (s.accounts.map fun a => (a.user.id, a.argon2idV1)).toList
  let known ← readVerifiers root
  unless verifiers.size == known.size && verifiers.toList.all (fun (id, v) => known.get? id == some v) do
    let list := (s.accounts.map fun a => ({ id := a.user.id, verifier := a.argon2idV1 } : Keyed))
    saveFile (verifiersPath root) (toJson list).compress.toUTF8
  let log ← Log.open (accountsPath root) (writable := true)
  -- Only the site's owner may read the accounts, as with everything in this folder.
  for path in [accountsPath root, (accountsPath root).addExtension "index"] do
    if ← path.pathExists then IO.Prim.setAccessRights path 0o600
  let head ← Repo.head? log
  let now := fun (scope : String) => match head with
    | some c => Repo.pointers log c scope
    | none => pure #[]
  let moves :=
    movesTo usersScope (← now usersScope) (s.accounts.map fun a => (a.user.login, encode a.user)) ++
    movesTo groupsScope (← now groupsScope) (s.groups.map fun g => (g.name, encode g)) ++
    movesTo sessionsScope (← now sessionsScope) (s.sessions.map fun v => (v.id, encode v)) ++
    movesTo limitsScope (← now limitsScope) #[("failures", encode s.failures), ("registrations", encode s.registrations)] ++
    movesTo grantsScope (← now grantsScope) (s.grants.map fun g => (g.id, encode g))
  if moves.isEmpty then return
  discard <| Repo.commit log author what #[] moves (head.map (·.link))

/-- The accounts as `accounts.json` kept them. -/
private def loadLegacy (root : System.FilePath) : IO State := do
  let text ← IO.FS.readFile (legacyPath root)
  let .ok (.obj fields) := Lean.Json.parse text | throw (IO.userError "Invalid host account store")
  -- Account files written before self-registration have no enrollment window.
  let fields := if fields.contains "registrations" then fields else fields.insert "registrations" (.arr #[])
  -- Account files written before groups have none.
  let fields := if fields.contains "groups" then fields else fields.insert "groups" (.arr #[])
  let fields := if fields.contains "grants" then fields else fields.insert "grants" (.arr #[])
  let .ok state := fromJson? (Lean.Json.obj fields) | throw (IO.userError "Invalid host account store")
  return state

/-- Move the accounts from `accounts.json` into their own database, if they are still there. The result is
read back and compared with the original before the old file is renamed `accounts.json.migrated`. Sessions
carry over, so nobody is signed out. Returns the number of accounts. -/
def migrate (root : System.FilePath) : IO (Option Nat) := withSiteWriter root do
  unless ← (legacyPath root).pathExists do return none
  if ← (accountsPath root).pathExists then
    throw (IO.userError s!"Both {legacyPath root} and {accountsPath root} exist. Move one of them aside.")
  let old ← loadLegacy root
  let s := { old with sessions := old.sessions.map fun v => { v with id := sessionKey v.id } }
  try
    save root s "local:migrate" "Moved the accounts from accounts.json"
    let back ← load root
    let same := back.accounts.size == s.accounts.size &&
      s.accounts.all (fun a => back.accounts.any fun b => b.user == a.user && b.argon2idV1 == a.argon2idV1) &&
      back.groups.size == s.groups.size && s.groups.all back.groups.contains &&
      back.sessions.size == s.sessions.size && s.sessions.all back.sessions.contains &&
      back.failures == s.failures && back.registrations == s.registrations
    unless same do throw (IO.userError "the moved accounts do not match accounts.json")
  catch e =>
    for path in [accountsPath root, (accountsPath root).addExtension "index", verifiersPath root] do
      if ← path.pathExists then IO.FS.removeFile path
    throw e
  IO.FS.rename (legacyPath root) ((legacyPath root).addExtension "migrated")
  return some s.accounts.size

/-- The namespaces a user may publish into: their own, their groups', and the global one for administrators,
which is the empty name. -/
def State.namespaces (s : State) (user : User) : Array String :=
  let mine := #[user.login] ++ (s.groups.filter (·.members.contains user.id)).map (·.name)
  if user.role == .admin then mine.push "" else mine

/-- An enabled account. -/
def State.user? (s : State) (id : String) : Option User :=
  ((s.accounts.find? (·.user.id == id)).map (·.user)).filter (·.enabled)

/-- Whether a user may open a notebook. A notebook named `SPACE/NAME` belongs to a user's or group's
namespace, and only that user, the group's members and administrators may open it. Any other notebook is
the whole site's. -/
def State.mayOpen (s : State) (id notebook : String) : Bool :=
  match s.user? id, notebook.splitOn "/" with
  | some _, [_] => true
  | some u, [space, _] => u.role == .admin || (s.namespaces u).contains space
  | _, _ => false


/-! ### Permissions

Every change that someone makes through the site needs a permission, and a permission is a proof about the
accounts as they are at that moment. `reading` takes the shared accounts lock, which changes to accounts
wait for, and hands its action the accounts as `Current σ`. Each permission is made from that `Current σ`
and carries the proof that it allows what it permits, so a function that takes one cannot be called for
someone who is not allowed.

`σ` names that one reading. A permission mentions it in its type, and `reading` returns only values whose
type was fixed before `σ` existed, so no permission can be kept and used after the lock is released, when
the accounts may have changed. Hiding `σ` in a pair would need a value in `Type 1`, which `IO` cannot
return. -/

/-- The accounts, as they are while the shared lock is held. -/
structure Current (σ : Type) where
  private mk ::
  private state : State

/-- Run an action with the accounts as they are now. Account changes wait until it ends. -/
def reading (root : System.FilePath) (action : (σ : Type) → Current σ → IO α) : IO α :=
  withAccountLock root false do action Unit ⟨← load root⟩

section
variable {σ : Type} (c : Current σ)

def Current.users : Array User := c.state.accounts.map (·.user)
def Current.groups : Array Group := c.state.groups
def Current.loginOf (id : String) : String := ((c.state.accounts.find? (·.user.id == id)).map (·.user.login)).getD "?"
/-- Whether a name is a user's or a group's, and so their namespace. -/
def Current.taken (name : String) : Bool :=
  c.state.accounts.any (·.user.login == name) || c.state.groups.any (·.name == name)
def Current.namespaces (user : User) : Array String := c.state.namespaces user

def Current.mayEdit (id : String) : Bool := (c.state.user? id).any (·.role != .reader)
def Current.isAdmin (id : String) : Bool := (c.state.user? id).any (·.role == .admin)
def Current.mayOpen (id notebook : String) : Bool := c.state.mayOpen id notebook
def Current.mayPublish (id space : String) : Bool := (c.state.user? id).any fun u => (c.state.namespaces u).contains space
/-- Editing a notebook needs both an editor's role and the right to open it. -/
def Current.mayWrite (id notebook : String) : Bool := c.mayEdit id && c.mayOpen id notebook
end

/-- Permission to put pages in a namespace and take them down. -/
structure Publish {σ : Type} (c : Current σ) (space : String) where
  user : String
  allowed : c.mayPublish user space = true

/-- Permission to edit a notebook. -/
structure Write {σ : Type} (c : Current σ) (notebook : String) where
  user : String
  allowed : c.mayWrite user notebook = true

/-- Permission to change the site's data as an editor, such as through a plugin's action. -/
structure Edit {σ : Type} (c : Current σ) where
  user : String
  allowed : c.mayEdit user = true

section
variable {σ : Type} (c : Current σ)
def Current.publish? (user space : String) : Option (Publish c space) :=
  if h : c.mayPublish user space then some ⟨user, h⟩ else none
def Current.write? (user notebook : String) : Option (Write c notebook) :=
  if h : c.mayWrite user notebook then some ⟨user, h⟩ else none
def Current.edit? (user : String) : Option (Edit c) :=
  if h : c.mayEdit user then some ⟨user, h⟩ else none
end

/-! ### The database socket

A request to the database socket carries a token. Its authority is what the account may do now, narrowed
by the token's grant, if it is one. -/

section
variable {σ : Type} (c : Current σ)
/-- Whether an account may read a scope: administrators every scope, others the public one. -/
def Current.mayRead (id scope : String) : Bool :=
  (c.state.user? id).any fun u => u.role == .admin || scope == publicScope
/-- What a request may read: what the account may read, narrowed by its grant. -/
def Current.visible (id : String) (limits : Limits) (scope : String) : Bool :=
  c.mayRead id scope && Limits.allows limits.read scope
/-- Whether a request may commit to each of these scopes. -/
def Current.mayCommit (id : String) (limits : Limits) (scopes : List String) : Bool :=
  c.isAdmin id && scopes.all (Limits.allows limits.write)
end

/-- Permission to commit to exactly these scopes through the socket. -/
structure CommitTo {σ : Type} (c : Current σ) (scopes : List String) where
  user : String
  limits : Limits
  allowed : c.mayCommit user limits scopes = true

def Current.commitTo? {σ : Type} (c : Current σ) (user : String) (limits : Limits) (scopes : List String) :
    Option (CommitTo c scopes) :=
  if h : c.mayCommit user limits scopes then some ⟨user, limits, h⟩ else none

/-- Whoever runs the `pudding` command on the site's files. They can change the files directly, so they
need no account. Only the command line and the tests make one; `capabilityTests` checks that. -/
structure Owner where
  private mk ::
  name : String

def Owner.commandLine (name : String) : Owner := ⟨name⟩

/-- Who may change the site's data directly: an editor, or the owner. -/
inductive Writer {σ : Type} (c : Current σ) where
  | editor (permission : Edit c)
  | owner (owner : Owner)

def Writer.name {σ : Type} {c : Current σ} : Writer c → String
  | .editor p => p.user
  | .owner o => o.name

end Pudding.Auth
