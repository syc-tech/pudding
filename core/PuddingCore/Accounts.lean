import PuddingCore.HostState
import Lean

/-! The site's accounts and groups, and the permissions they give. This module needs no cryptography, so
the rest of Pudding can take permissions without depending on how people sign in (`PuddingCore.Auth`). -/

namespace Pudding.Auth
open Lean

inductive Role where
  | reader | editor | admin
  deriving BEq, ToJson, FromJson

structure User where
  id : String
  login : String
  role : Role
  enabled : Bool := true
  deriving ToJson, FromJson

structure Verifier where
  salt : String
  digest : String
  deriving ToJson, FromJson

structure Account where
  user : User
  argon2idV1 : Verifier
  deriving ToJson, FromJson

structure Session where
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

structure State where
  accounts : Array Account := #[]
  groups : Array Group := #[]
  sessions : Array Session := #[]
  failures : Array Int := #[]
  registrations : Array Int := #[]
  deriving ToJson, FromJson

def dir (root : System.FilePath) := root / ".pudding" / "auth"
def statePath (root : System.FilePath) := dir root / "accounts.json"

def load (root : System.FilePath) : IO State := do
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

def save (root : System.FilePath) (s : State) :=
  saveFile (statePath root) (toJson s).compress.toUTF8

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

/-- Permission to commit anything, as an administrator. -/
structure Admin {σ : Type} (c : Current σ) where
  user : String
  allowed : c.isAdmin user = true

section
variable {σ : Type} (c : Current σ)
def Current.publish? (user space : String) : Option (Publish c space) :=
  if h : c.mayPublish user space then some ⟨user, h⟩ else none
def Current.write? (user notebook : String) : Option (Write c notebook) :=
  if h : c.mayWrite user notebook then some ⟨user, h⟩ else none
def Current.edit? (user : String) : Option (Edit c) :=
  if h : c.mayEdit user then some ⟨user, h⟩ else none
def Current.admin? (user : String) : Option (Admin c) :=
  if h : c.isAdmin user then some ⟨user, h⟩ else none
end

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
