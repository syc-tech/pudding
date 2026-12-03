import PuddingDB.Repo

/-! A fixed history, used to test that older databases upgrade exactly. The same code wrote the files in
`tests/fixtures/format*`, with the program of each format. It has trees deep enough to branch, pointer names
with long shared prefixes, deleted pointers, a scope that is emptied, commits that started from an older
version, an empty commit, and text outside ASCII. Keep this file compiling with older versions of the
database, so that a new fixture can be written the same way. -/

namespace FormatHistory
open PuddingDB PuddingDB.Repo PuddingDB.Log

structure Step where
  author : String
  message : String
  changes : Array Change := #[]
  moves : Array Move := #[]
  /-- The commit this one started from, counting from the first. -/
  base : Option Nat := none

def row (i : Nat) : Value := .ctor "Row" #[("n", .int i), ("text", .str s!"row {i}")]

def ints (xs : List Nat) : Array Value := (xs.map fun (i : Nat) => Value.int i).toArray

def put (scope name : String) (value : Value) (layout : Option Value := none) : Move :=
  ⟨scope, name, some { value, layout }⟩

def drop (scope name : String) : Move := ⟨scope, name, none⟩

def steps : List Step := [
  { author := "ada", message := "Start"
    changes := #[⟨"main", ints (List.range 40), #[]⟩, ⟨"public", ((List.range 5).map (row ·.succ)).toArray, #[]⟩]
    moves := ((List.range 30).map fun i => put "notes/demo" s!"row/r{i}" (row i) (some (.str "md"))).toArray ++
      #[put "notes/demo" "meta/members" (.seq #[.str "ada"])] },
  { author := "bo", message := "Edit rows", base := some 0
    changes := #[⟨"main", ints ((List.range 20).map (· + 100)), ints (List.range 10)⟩]
    moves := #[put "notes/demo" "row/r5" (row 500) (some (.str "md")), drop "notes/demo" "row/r7"] },
  { author := "ada", message := "Long names", base := some 1
    changes := #[⟨"other", ((List.range 5).map fun (j : Nat) => Value.seq #[.int j, .str "x"]).toArray, #[]⟩]
    moves := ((List.range 20).map fun j => put "notes/demo" s!"row/r1234567890/{j}" (row (1000 + j))).toArray },
  { author := "bo", message := "Started before the long names", base := some 1
    changes := #[⟨"other", #[], ((List.range 5).map fun (j : Nat) => Value.seq #[.int j, .str "x"]).toArray⟩]
    moves := ((List.range 10).map fun i => drop "notes/demo" s!"row/r{i + 10}").toArray },
  { author := "çé", message := "Ünïcode ✓", base := some 3
    changes := #[⟨"main", #[.str "ç✓"], #[]⟩]
    moves := #[put "notes/demo" "über/ç" (.str "ünïcode"), put "notes/demo" "with space" (.int (-5)),
      put "public" "ada/page.html" (row 7) (some (.seq #[.str "layout", .int 1]))] },
  { author := "ada", message := "Nothing" },
  { author := "bo", message := "Empty the main scope", base := some 5
    changes := #[⟨"main", #[], ints ((List.range 30).map (· + 10)) ++ ints ((List.range 20).map (· + 100)) ++ #[.str "ç✓"]⟩]
    moves := #[drop "notes/demo" "meta/members"] },
  { author := "ada", message := "Refill", base := some 6
    changes := #[⟨"main", ints (List.range 6), #[]⟩] }]

/-- Write the history into a new log. -/
def write (path : System.FilePath) : IO (Array Commit) := do
  let log ← Log.open path (writable := true)
  let mut made : Array Commit := #[]
  for s in steps do
    let base := (s.base.bind (made[·]?)).map (·.link)
    made := made.push (← commit log s.author s.message s.changes s.moves base)
  return made

end FormatHistory
