import PuddingCore.Accounts
import PuddingDB.Datalog

/-! What people other than administrators may read through the database socket.

The one rule (`State.mayRead`) says what anyone may read anywhere. The socket asks a second question on top
of it, which administrators answer with a Datalog program, so that a site can open the socket wider or keep
it narrow without changing Pudding. The program can only narrow the rule, never widen it: a scope must
pass both. Administrators always read what the rule allows.

The program is run over three relations of facts, and its output relation lists the scopes the asker may
read:

- `Asker`: the one asking, with `login` and `role` (`reader`, `editor` or `admin`).
- `Member`: each group the asker is in, with `group` and `login`.
- `Scope`: each scope of the version being read, with `name`, and `space`, the namespace of a notebook's
  scope (`notes/SPACE/NAME`), or "" for any other scope.

With no program, only the public scope is readable. -/

namespace Pudding.Auth.ReadPolicy
open PuddingDB

structure Asker where
  login : String
  role : String
  deriving Encode, Decode

structure Member where
  group : String
  login : String
  deriving Encode, Decode

structure Scope where
  name : String
  space : String
  deriving Encode, Decode

def aliases : Query.Aliases :=
  [("Asker", schemaOf Asker), ("Member", schemaOf Member), ("Scope", schemaOf Scope)]

private def roleText : Role → String
  | .reader => "reader" | .editor => "editor" | .admin => "admin"

/-- The namespace a scope's notebook belongs to, or "". -/
def spaceOfScope (scope : String) : String :=
  match after? "notes/" scope with
  | some notebook => match notebook.splitOn "/" with
    | [space, _] => space
    | _ => ""
  | none => ""

/-- The facts a policy is run over, for one asker. -/
def facts (user : User) (groups : Array Group) (scopes : Array String) : Array Value :=
  #[encode ({ login := user.login, role := roleText user.role } : Asker)] ++
  (groups.filter (·.members.contains user.id)).map (fun g => encode ({ group := g.name, login := user.login } : Member)) ++
  scopes.map fun s => encode ({ name := s, space := spaceOfScope s } : Scope)

/-- The scopes a policy allows. Every row must be a single string. A program that fails allows nothing. -/
def run (program : Datalog.Program) (values : Array Value) : IO (Except String (Std.HashSet String)) := do
  match ← Datalog.run program aliases (View.ofValues values) .execute (some 1000000) with
  | .error e => return .error e
  | .ok result =>
    let .ok (rows : Array (Array Lean.Json)) := result.getObjValAs? (Array (Array Lean.Json)) "rows"
      | return .error "the policy's output is not a list of rows"
    let mut out : Std.HashSet String := {}
    for row in rows do
      let #[.str scope] := row | return .error "each row of the policy's output must be one scope name"
      out := out.insert scope
    return .ok out

/-- Parse a policy, and run it once on example facts, so a broken one is refused when it is set rather
than when someone reads. -/
def check (text : String) : IO (Except String Datalog.Program) := do
  let .ok json := Lean.Json.parse text | return .error "The policy is not JSON."
  let .ok (program : Datalog.Program) := Lean.fromJson? json | return .error "The policy is not a Datalog program."
  let user : User := { id := "example", login := "example", role := .reader }
  match ← run program (facts user #[⟨"group", #["example"]⟩] #[publicScope, "notes/example/n", "data"]) with
  | .error e => return .error s!"The policy does not run: {e}"
  | .ok _ => return .ok program

/-- What the policy lets a person read among these scopes, as the accounts are now. A policy that fails
to run allows nothing, and so does an account that cannot sign in. -/
def allowed {σ : Type} (c : Current σ) (id : String) (scopes : Array String) : IO (String → Bool) := do
  let some user := c.user? id | return fun _ => false
  let some text := c.readPolicy | return (· == publicScope)
  let .ok json := Lean.Json.parse text | return fun _ => false
  let .ok (program : Datalog.Program) := Lean.fromJson? json | return fun _ => false
  match ← run program (facts user c.groups scopes) with
  | .ok found => return found.contains
  | .error _ => return fun _ => false

end Pudding.Auth.ReadPolicy
