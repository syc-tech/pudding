import PuddingDB.History
import PuddingDB.Rule

/-! The server's translations. Rules are stored in the `rules` scope, one pointer per rule. Every query
sees the visible objects and what the rules read from them, so an application queries its own types
without knowing which format or shape the objects are stored in. A translated object can be written
back: only the place it was read from changes. -/

namespace PuddingDB.Translate
open History Repo

def scope := "rules"

def rules (v : Version) : IO (Array (String × Rule)) := do
  match v.log, v.commit with
  | some log, some commit =>
    return (← pointers log commit scope).filterMap fun (name, t) =>
      ((decode t.value : Except String Rule).toOption).map (name, ·)
  | _, _ => return #[]

/-- The visible objects, and what each rule reads from each of them. Translated objects are not
translated again. -/
def translated (view : View) (rules : Array Rule) : View :=
  view.extend <| view.objects.foldl (init := #[]) fun acc (_, obj) =>
    rules.foldl (init := acc) fun acc r => match r.lens.get obj with
      | some d => acc.push d
      | none => acc

/-- Where a translated object was read from: a pointer, a place inside its target, and the rule. -/
structure Origin where
  rule : String
  scope : String
  name : String
  path : List Step
  deriving Lean.ToJson, Lean.FromJson, Repr, BEq

/-- Every translated object that matches a type, with where it was read from. Only pointers are
searched, since a write must say which pointer changes. -/
def origins (v : Version) (visible : String → Bool) (rules : Array (String × Rule)) (schema : Schema) :
    IO (Array (Value × Origin)) := do
  let (some log, some commit) := (v.log, v.commit) | return #[]
  let mut out := #[]
  for s in (← Repo.scopes log commit).filter visible do
    for (name, t) in ← pointers log commit s do
      for (ruleName, r) in rules do
        for (path, view) in r.occurrences t.value do
          if schema.accepts 0 view then out := out.push (view, ⟨ruleName, s, name, path⟩)
  return out

/-- Write a changed translated object back where it was read from. The rest of the pointer's target,
and its layout, stay as they were. -/
def put (root : System.FilePath) (author base : String) (origin : Origin) (value : Value) :
    IO (Except String String) := do
  let head ← Version.current root
  let some version ← head.find? base | return .error "unknown base"
  let some (_, rule) := (← rules version).find? (·.1 == origin.rule) | return .error s!"no rule {origin.rule}"
  let some target ← version.pointer? origin.scope origin.name | return .error s!"no pointer {origin.name}"
  let lens := (focus origin.path).comp rule.lens
  let some written := lens.put value target.value
    | return .error "this value cannot be written there: it would not read back as written"
  let move : Move := ⟨origin.scope, origin.name, some { target with value := written }⟩
  match ← publish root author { base, message := s!"Write through {origin.rule}", changes := #[], moves := some #[move] } with
  | .ok id => return .ok id
  | .error e => return .error s!"{repr e}"

end PuddingDB.Translate
