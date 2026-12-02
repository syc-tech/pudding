import Lean
import PuddingCore.MarkdownFormat

/-! Lean files as syntax trees, read with Lean's own parser and the file's imports. A node is a constructor
named by its syntax kind, such as `Lean.Parser.Command.theorem`, holding its children in order; a token is
a string; a name is `Lean.ident`. The layout holds the whitespace and comments around each token, so a
file prints back byte for byte, and an edited tree keeps the spelling of everything else.

Commands that change what later commands can parse, such as `open`, `namespace`, `syntax` and `notation`,
are elaborated; nothing else is, so reading a file costs about as much as loading its imports.

Parsing needs the imports, so it is IO, and Lean cannot prove the format laws about IO functions. The same
checks run when the file is read and written instead: a file that does not print back exactly is kept as
raw text, and a tree that does not parse back to itself is not written. -/

namespace Pudding.LeanFormat
open Lean Elab PuddingDB
open MarkdownFormat (Layout)

/-- Loading imports runs their initializers, which Lean allows only after this. -/
@[implemented_by enableInitializersExecution] opaque enableInitializers : BaseIO Unit

/-- Where imports are found: the toolchain, and the build outputs of a Lake project and its packages. -/
def searchPath (project : System.FilePath) : IO Unit := do
  let packages := project / ".lake" / "packages"
  let entries ← if ← packages.pathExists then packages.readDir else pure #[]
  let dirs := #[project / ".lake" / "build" / "lib" / "lean"] ++
    entries.map fun e => e.path / ".lake" / "build" / "lib" / "lean"
  initSearchPath (← findSysroot) dirs.toList

/-- Commands that change what later commands can parse. -/
def changesParsing (k : SyntaxNodeKind) : Bool :=
  [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end, ``Parser.Command.open,
    ``Parser.Command.syntax, ``Parser.Command.macro, ``Parser.Command.notation, ``Parser.Command.mixfix,
    ``Parser.Command.syntaxAbbrev, ``Parser.Command.syntaxCat, ``Parser.Command.macro_rules,
    ``Parser.Command.elab, ``Parser.Command.elab_rules, ``Parser.Command.in].contains k

/-- Parse a file into its header and commands, or say why it cannot be, and pass them to `k`.
Imports stay loaded until the process ends, which is why `pudding-lean` reads files in a process of its
own. Only parse errors count: a command that
changes parsing is elaborated, and if that fails, for example because `open Foo (bar)` names something
defined in this file, parsing goes on without it. -/
def withCommands (path : String) (input : String) (k : Array Syntax → α) : IO (Except String α) := do
  enableInitializers
  let ictx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader ictx
  let (env, messages) ← processHeader header {} messages ictx
  if messages.hasErrors then
    return .error (← (messages.toList.find? (·.severity == .error)).mapM (·.toString)).get!
  let mut commands : Array Syntax := #[header.raw]
  let mut pstate := parserState
  let mut state := Command.mkState env messages {}
  let mut failure : Option String := none
  repeat
    let scope := state.scopes.head!
    let pmctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let (cmd, ps, msgs) := Parser.parseCommand ictx pmctx pstate {}
    pstate := ps
    if msgs.hasErrors then
      failure := some (← (msgs.toList.find? (·.severity == .error)).mapM (·.toString)).get!
      break
    commands := commands.push cmd
    if Parser.isTerminalCommand cmd then break
    if changesParsing cmd.getKind then
      let ctx : Command.Context := { fileName := path, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
      if let .ok (_, s) ← ((Command.elabCommand cmd ctx).run state).toBaseIO then
        state := { s with messages := {} }
  return match failure with
    | some e => .error e
    | none => .ok (k commands)

/-! ### Trees and layouts -/

/-- A fresh copy of a string, so nothing refers to the imports' memory. -/
def copy (s : String) : String := String.ofList s.toList

partial def toValue : Syntax → Value
  | .node _ kind args => .ctor (copy kind.toString) #[("args", .seq (args.map toValue))]
  | .atom _ val => .str (copy val)
  | .ident _ raw _ _ => .ctor "Lean.ident" #[("name", .str (copy raw.toString))]
  | .missing => .ctor "Lean.missing" #[]

/-- The whitespace and comments before and after each token. -/
partial def layoutOf : Syntax → Layout
  | .node _ _ args => .node #[] (args.map layoutOf)
  | .atom info _ | .ident info _ _ _ =>
    match info with
    | .original lead _ trail _ =>
      let l := copy lead.toString
      let t := copy trail.toString
      if l.isEmpty && t == " " then .dflt else .node #[l, t] #[]
    | _ => .dflt
  | .missing => .dflt

/-- Print a tree with its layout. Tokens without a layout are followed by one space. -/
partial def printTree (v : Value) (l : Layout) : Option String :=
  match v with
  | .str s => some (l.tok 0 "" ++ s ++ l.tok 1 " ")
  | .ctor "Lean.ident" #[("name", .str n)] => some (l.tok 0 "" ++ n ++ l.tok 1 " ")
  | .ctor "Lean.missing" #[] => none
  -- Alternative readings of the same text: print it once.
  | .ctor "choice" #[("args", .seq xs)] => do printTree (← xs[0]?) (l.child 0)
  | .ctor _ #[("args", .seq xs)] => do
    let mut out := ""
    for (x, i) in xs.zipIdx do out := out ++ (← printTree x (l.child i))
    return out
  | _ => none

def moduleName := "Lean.module"

def rawValue (s : String) : Value := .ctor "Lean.raw" #[("source", .str s)]

/-- Read a Lean file in this process. A file that does not parse, or does not print back exactly, is kept
raw. -/
def readHere (path input : String) : IO (Value × Option Layout) := do
  let parsed ← withCommands path input fun commands =>
    (Value.ctor moduleName #[("args", .seq (commands.map toValue))], Layout.node #[] (commands.map layoutOf))
  let .ok (value, layout) := parsed | return (rawValue input, none)
  if printTree value layout == some input then return (value, some layout)
  return (rawValue input, none)

/-- Read a Lean file in a `pudding-lean` process next to this program, so the imports' memory is
returned when it ends. The file's project is `project`. -/
def read (project : System.FilePath) (path input : String) : IO (Value × Option Layout) := do
  let exe := (← IO.appDir) / "pudding-lean"
  let spawn : IO.Process.SpawnArgs := { cmd := exe.toString, args := #[project.toString, path] }
  let child ← IO.Process.spawn { spawn with stdin := .piped, stdout := .piped, stderr := .null }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let _ := stdin
  let out ← child.stdout.readToEnd
  let code ← child.wait
  if code != 0 then return (rawValue input, none)
  let .ok json := Lean.Json.parse out | return (rawValue input, none)
  let .ok v := json.getObjValAs? Value "value" | return (rawValue input, none)
  let layout := match json.getObjValAs? Value "layout" with
    | .ok l => (decode l : Except String Layout).toOption
    | .error _ => none
  return (v, layout)

/-- What `pudding-lean` does: read one file from standard input and print its tree and layout. -/
def serveRead (project path : String) : IO Unit := do
  searchPath project
  let input ← (← IO.getStdin).readToEnd
  let (v, l) ← readHere path input
  IO.println (Lean.Json.mkObj ([("value", Lean.toJson v)] ++
    (l.map fun l => [("layout", Lean.toJson (encode l))]).getD [])).compress

/-- Write a Lean file: only if the text parses back to exactly this tree. -/
def write (project : System.FilePath) (path : String) (v : Value) (l : Option Layout) : IO (Option String) := do
  let text? := match v, l with
    | .ctor "Lean.raw" #[("source", .str s)], none => some s
    | v, some l => printTree v l
    | v, none => printTree v .dflt
  let some text := text? | return none
  if (← read project path text).1 == v then return some text else return none

end Pudding.LeanFormat
