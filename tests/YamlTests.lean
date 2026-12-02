import PuddingCore.YamlFormat
open Pudding PuddingDB

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

/-- A YAML value as JSON, to compare with the test suite's expected JSON. -/
partial def toJson : Value → Lean.Json
  | .ctor "Yaml.map" args => Lean.Json.mkObj (args.toList.map fun (k, v) => (k, toJson v))
  | .seq xs => .arr (xs.map toJson)
  | .str s => .str s
  | .int n => Lean.toJson n
  | .ctor "Bool.true" #[] => .bool true
  | .ctor "Bool.false" #[] => .bool false
  | .ctor "Yaml.null" #[] => .null
  | .ctor "Yaml.float" #[("text", .str t)] => (Lean.Json.parse t).toOption.getD (.str t)
  | v => .str s!"?{repr v}"

def numbersEqual (a b : Lean.Json) : Bool := a.compress == b.compress

/-- Check one input. Returns whether it was read fully, and whether that was right. -/
def checkOne (name source : String) (expected : Option Lean.Json) (invalid : Bool) (verbose : Bool) :
    IO (Bool × Bool) := do
  let (v, l) := YamlFormat.format.parse source
  check (YamlFormat.format.print v l == some source) s!"{name}: does not print back exactly"
  let parsed := l.isSome
  if !parsed then return (false, true)
  if invalid then
    if verbose then IO.println s!"{name}: accepted invalid YAML"
    return (true, false)
  match expected with
  | some j =>
    let ok := (toJson v).compress == j.compress
    if !ok && verbose then IO.println s!"{name}: {(toJson v).compress.take 200}\n   expected {j.compress.take 200}"
    return (true, ok)
  | none => return (true, true)

/-- Every place in a value that holds a string. -/
partial def stringPaths (v : Value) (path : List Step := []) : Array (List Step) :=
  match v with
  | .str _ => #[path.reverse]
  | .seq xs => xs.zipIdx.foldl (fun acc (w, i) => acc ++ stringPaths w (.item i :: path)) #[]
  | .ctor _ args => args.foldl (fun acc (k, w) => acc ++ stringPaths w (.arg k :: path)) #[]
  | _ => #[]

/-- Change strings one at a time; each prints with the old layout, reads back, and changes one line. -/
def editStrings (name source : String) : IO Nat := do
  let (v, l) := YamlFormat.format.parse source
  let mut n := 0
  for path in (stringPaths v).extract 0 25 do
    let some (.str old) := Value.at? v path | continue
    -- Values written over several lines, such as folded `>` scalars, cannot change by just one line.
    let inline := (source.splitOn "\n").any fun line =>
      let before := ((line.splitOn old).head?.getD "").trimAscii.toString
      line.contains old && (before.contains ':' || before.startsWith "-" || before.contains '[' || before.contains ',')
    if old.contains '\n' || !inline then continue
    for replacement in [old ++ " x", "needs: \"quoting\" # here", "", "true"] do
      if replacement == old then continue
      let some edited := Value.replace v path (.str replacement) | continue
      let some text := YamlFormat.format.print edited l
        | throw (IO.userError s!"{name}: an edit at {repr path} was refused")
      let a := (source.splitOn "\n").toArray
      let b := (text.splitOn "\n").toArray
      let changed := (List.range (min a.size b.size)).filter (fun k => a[k]! != b[k]!)
      check (a.size == b.size && changed.length == 1) s!"{name}: replacing {repr old} with {repr replacement} changed {changed.length} lines, from {a.size} to {b.size}"
      n := n + 1
  return n

def main (args : List String) : IO Unit := do
  let verbose := args.contains "-v"
  if let some i := args.toArray.findIdx? (· == "-d") then
    -- Show the first line at which a file stops parsing.
    let ls := (← IO.FS.readFile args.toArray[i + 1]!).splitOn "\n"
    for k in [1:ls.length + 1] do
      let pre := "\n".intercalate (ls.take k)
      if (YamlFormat.parseDoc pre).isNone || (YamlFormat.parseDoc pre).bind (fun (v, l) => YamlFormat.printDoc v l) != some pre then
        IO.println s!"line {k}: {ls[k - 1]!}"
        return
    return
  -- Folded scalars: lines fold to spaces, blank lines to line breaks, and an edit rewrites only the lines it touches.
  let src := "run: >\n  echo one\n  two\n\n  three\nkeep: >-\n  a\n  b\n"
  let (v, l) := YamlFormat.format.parse src
  check (l.isSome && YamlFormat.format.print v l == some src) "folded round trip"
  check (Value.at? v [.arg "run"] == some (.str "echo one two\nthree\n") && Value.at? v [.arg "keep"] == some (.str "a b")) s!"folded values: {repr v}"
  let some edited := Value.replace v [.arg "run"] (.str "echo one two\nthree four\n") | throw (IO.userError "replace")
  check (YamlFormat.format.print edited l == some "run: >\n  echo one\n  two\n\n  three four\nkeep: >-\n  a\n  b\n")
    s!"a folded edit: {YamlFormat.format.print edited l}"
  let some edited := Value.replace v [.arg "keep"] (.str "  leading spaces") | throw (IO.userError "replace")
  check ((YamlFormat.format.print edited l).map (·.contains "keep: \"  leading spaces\"") == some true || (YamlFormat.format.print edited l).map (·.contains "keep: '  leading spaces'") == some true)
    s!"text that cannot be folded is quoted: {YamlFormat.format.print edited l}"
  -- Real files.
  for path in ["docs/site.yml"] do
    let source ← IO.FS.readFile path
    let (_, l) := YamlFormat.format.parse source
    check l.isSome s!"{path} should be read fully"
    check (YamlFormat.format.print (YamlFormat.format.parse source).1 l == some source) s!"{path} round trip"
    discard <| editStrings path source
  -- Adding and removing keys keeps everything else as written.
  let src := "# settings\na:   1   # one\nb:\n    - x\n    - 'y'\n"
  let (v, l) := YamlFormat.format.parse src
  check l.isSome "settings parse"
  let .ctor n fields := v | throw (IO.userError "not a mapping")
  let edited := Value.ctor n ((fields.filter (·.1 != "a")).push ("c", .str "z"))
  let out := YamlFormat.format.print edited l
  check (out == some "# settings\nb:\n    - x\n    - 'y'\nc: z\n") s!"keys: {out}"
  let more := Value.ctor n (fields.map fun (k, w) => if k == "b" then (k, .seq #[.str "x", .str "y", .str "w"]) else (k, w))
  check (YamlFormat.format.print more l == some "# settings\na:   1   # one\nb:\n    - x\n    - 'y'\n    - w\n")
    s!"items: {YamlFormat.format.print more l}"
  -- More real files, listed one per line in a file given with `--files`.
  if let some i := args.toArray.findIdx? (· == "--files") then
    let list ← IO.FS.readFile args.toArray[i + 1]!
    let mut full := 0
    let mut n := 0
    let mut edits := 0
    for path in list.splitOn "\n" |>.filter (!·.isEmpty) do
      let source ← IO.FS.readFile path
      n := n + 1
      let (v, l) := YamlFormat.format.parse source
      check (YamlFormat.format.print v l == some source) s!"{path} round trip"
      if l.isSome then
        full := full + 1
        edits := edits + (← editStrings path source)
      else if verbose then IO.println s!"kept raw: {path}"
    IO.println s!"{n} real files: all print back exactly; {full} read fully; {edits} string edits each changed one line"
    return
  -- The YAML test suite, if a copy is given.
  let some dir := args.find? (fun a => a != "-v") | IO.println "yaml tests passed (no test suite given)"; return
  let mut read := 0
  let mut wrong := #[]
  let mut total := 0
  for entry in ← System.FilePath.readDir dir do
    let cases ← do
      if ← (entry.path / "in.yaml").pathExists then pure #[entry.path]
      else (← entry.path.readDir).map (·.path) |>.filterM fun p => (p / "in.yaml").pathExists
    for c in cases do
      total := total + 1
      let source ← IO.FS.readFile (c / "in.yaml")
      let invalid ← (c / "error").pathExists
      let expected ← do
        if ← (c / "in.json").pathExists then pure (Lean.Json.parse (← IO.FS.readFile (c / "in.json"))).toOption
        else pure none
      let (r, ok) ← checkOne c.toString source expected invalid verbose
      if r then read := read + 1
      if !ok then wrong := wrong.push c.fileName.get!
  IO.println s!"{total} suite inputs: all print back exactly; {read} read fully; {wrong.size} read differently from the suite"
  check wrong.isEmpty s!"read differently: {wrong}"
  IO.println "yaml tests passed"
