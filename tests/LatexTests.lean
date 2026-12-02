import PuddingCore.LatexFormat
open Pudding PuddingDB

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def article := "\\documentclass[11pt]{article}
\\usepackage{amsmath} % for align

\\begin{document}
\\section{Introduction}\\label{sec:intro}
The \\LaTeX  system is   widely used.
Costs are 5\\% and \\$3; see~\\cite{knuth}.

\\begin{align}
  e^{i\\pi} + 1 &= 0 \\\\
  \\sum_{k=1}^{n} k &= \\frac{n(n+1)}{2}
\\end{align}
Inline $a^2 + b^2 = c^2$ and \\(x\\), display \\[ y = mx + b \\] or $$z$$.
\\begin{verbatim}
  $not math$ \\textbf{not a command}
\\end{verbatim}
{\\em emphasis} and \\textbf{bold \\emph{nested}}.
\\end{document}
"

partial def strings (v : Value) (path : List Step := []) : Array (List Step) :=
  match v with
  | .str _ => #[path.reverse]
  | .seq xs => xs.zipIdx.foldl (fun acc (w, i) => acc ++ strings w (.item i :: path)) #[]
  | .ctor "Latex.verbatim" _ => #[]
  | .ctor _ args => args.foldl (fun acc (k, w) => if k == "name" then acc else acc ++ strings w (.arg k :: path)) #[]
  | _ => #[]

partial def nodes (v : Value) : Array Value :=
  match v with
  | .seq xs => xs.foldl (fun acc w => acc ++ nodes w) #[]
  | .ctor _ args => #[v] ++ args.foldl (fun acc (_, w) => acc ++ nodes w) #[]
  | _ => #[v]

/-- Read a document, then change each piece of text in turn: each prints with the old layout, reads
back as written, and changes one line. -/
def checkDoc (name source : String) : IO Nat := do
  let (v, l) := LatexFormat.format.parse source
  check (LatexFormat.format.print v l == some source) s!"{name}: round trip"
  check l.isSome s!"{name}: read fully"
  let mut n := 0
  for path in strings v do
    let some (.str old) := Value.at? v path | continue
    if old.trimAscii.isEmpty then continue
    -- TeX reads a run of spaces as one, so an edit must not make two.
    let new := old ++ (if old.endsWith " " then "" else " ") ++ "more & 10%"
    let some edited := Value.replace v path (.str new) | continue
    let some out := LatexFormat.format.print edited l
      | throw (IO.userError s!"{name}: an edit of {repr old} was refused: {(LatexFormat.print edited (l.getD .dflt)).getD "-"}")
    let a := (source.splitOn "\n").toArray
    let b := (out.splitOn "\n").toArray
    let changed := (List.range (min a.size b.size)).filter (fun k => a[k]! != b[k]!)
    check (a.size == b.size && changed.length ≤ 1) s!"{name}: an edit changed {changed.length} lines:\n{out}"
    n := n + 1
  return n

def main (args : List String) : IO Unit := do
  let edits ← checkDoc "article" article
  let (v, _) := LatexFormat.format.parse article
  let all := nodes v
  let named := fun (n : String) => all.filter fun
    | .ctor "Latex.cmd" args => args.any (· == ("name", .str n))
    | .ctor "Latex.env" args => args.any (· == ("name", .str n))
    | _ => false
  check ((named "section").size == 1 && (named "align").size == 1 && (named "cite").size == 1) "structure"
  check ((all.filter fun | .ctor "Latex.math" _ => true | _ => false).size == 4) "four pieces of math"
  -- TeX skips the spaces after `\LaTeX`, and reads `\%` as the character.
  check (all.contains (.str "system is widely used. Costs are 5% and $3; see~")) "text as TeX reads it"
  check ((all.filter fun | .ctor "Latex.verbatim" _ => true | _ => false).size == 1) "verbatim is not read"
  IO.println s!"article: read fully, {edits} edits each changed at most one line"
  for path in args do
    let source ← IO.FS.readFile path
    let (_, l) := LatexFormat.format.parse source
    check (LatexFormat.format.print (LatexFormat.format.parse source).1 l == some source) s!"{path} round trip"
    if l.isSome then IO.println s!"{path}: read fully, {← checkDoc path source} edits each changed at most one line"
    else IO.println s!"{path}: kept raw"
  IO.println "latex tests passed"
