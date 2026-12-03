import PuddingDB.View
import Leancrypto.Sha2
open PuddingDB PuddingDB.Log PuddingDB.Repo PuddingDB.Merkle

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def failure (act : IO α) : IO String := do
  try
    discard act
    pure ""
  catch e => pure (toString e)

private def sameSet (a b : Array Value) : Bool :=
  a.size == b.size && (Std.HashSet.ofArray a).size == a.size && b.all (Std.HashSet.ofArray a).contains

private def object (id : Nat) (title : String) : Value :=
  .make "Row" #[("id", .int id), ("title", .str title), ("tags", .seq #[.str "a", .int (-5), .seq #[]]),
    ("body", .str "a long value that is stored on its own and shared by every object"),
    ("flag", .ctor "Bool.true" #[])]

private def commitOf (log : Log) (h : Hash) : IO Commit := do
  let mut next ← head? log
  repeat
    let some c := next | throw (IO.userError "missing commit")
    if c.hash == h then return c
    next ← c.previous.mapM (getCommit log)
  throw (IO.userError "missing commit")

private def size (path : System.FilePath) : IO Nat := return (← path.metadata).byteSize.toNat

private def basics (dir : System.FilePath) : IO Unit := do
  let path := dir / "basics.pudding"
  let log ← Log.open path (writable := true)
  check (← head? log).isNone "a new database has no commits"
  let values := #[.str "", .str "x", .str "0", .int 0, .int (-7), .int (10 ^ 60), .seq #[], .ctor "[]" #[],
    .ctor "" #[("", .str "")], .ctor "@" #[("0", .int 1)], .seq #[.int 1], .seq #[.int 1, .int 1],
    .seq ((Array.range 30).map fun (n : Nat) => Value.int (Int.ofNat n)), .str (String.ofList (List.replicate 200000 'é')),
    object 1 "one", .ctor "Wrap" #[("inner", object 1 "one")]]
  let c ← commit log "me" "first" #[{ scope := "main", add := values }]
  check (c.author == "me" && c.message == "first" && c.previous.isNone) "commit details"
  check (sameSet (← members log c "main") values) "every value is read back exactly"
  check (← members log c "other").isEmpty "a missing scope is empty"
  let reader ← Log.open path
  let some again ← head? reader | throw (IO.userError "missing commit")
  check (again.hash == c.hash && sameSet (← members reader again "main") values) "reopen for reading"
  check ((← failure (commit reader "x" "x" #[{ scope := "main", add := #[.str "new"] }])) != "") "readers cannot write"
  -- A failed commit changes nothing, and the next one still works.
  let before ← IO.FS.readBinFile path
  for (change, reason) in [({ scope := "main", add := #[.int 0] : Change }, "already in scope"),
      ({ scope := "main", remove := #[.int 99] }, "not in scope"),
      ({ scope := "main", add := #[.int 5, .int 5] }, "repeated"),
      ({ scope := "main", add := #[.ctor "P" #[("b", .int 1), ("a", .int 1)]] }, "canonical")] do
    check (((← failure (commit log "x" "x" #[{ scope := "extra", add := #[.str "x"] }, change])).splitOn reason).length > 1)
      s!"expected an error: {reason}"
  check ((← failure (commit log "x" "x" #[{ scope := "a" }, { scope := "a" }])) != "") "repeated scope"
  check ((← IO.FS.readBinFile path) == before) "a failed commit does not change the file"
  let c2 ← commit log "me" "second" #[{ scope := "main", remove := values }]
  check (← members log c2 "main").isEmpty "remove everything"
  check (sameSet (← members log c "main") values) "the first version can still be read"
  discard log.verify

/-- Compare random edits with a simple model. Read every version directly. -/
private def randomEdits (dir : System.FilePath) : IO Unit := do
  let path := dir / "random.pudding"
  let rng ← IO.mkRef 42
  let roll := fun (n : Nat) => do
    rng.modify fun s => (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    return ((← rng.get) / 2 ^ 33) % n
  let mut log ← Log.open path (writable := true)
  let mut model : Array Value := #[]
  let mut pointers : Std.TreeMap String Target := {}
  let mut versions := #[]
  for step in [0:80] do
    let mut add := #[]
    let mut remove := #[]
    -- Grow, then shrink, so that leaves become branches and branches become leaves again.
    let growing := (step / 20) % 2 == 0
    for value in model do if (← roll 10) < (if growing then 1 else 4) then remove := remove.push value
    for _ in [0:← roll (if growing then 30 else 3)] do
      let value := object (← roll 200) s!"title {← roll 3}"
      unless model.contains value || add.contains value do add := add.push value
    if step == 45 then
      add := #[]
      remove := model
    let mut moves := #[]
    let mut named : Std.HashSet String := {}
    for _ in [0:← roll 6] do
      let name := s!"pointer/{← roll 60}"
      unless named.contains name do
        named := named.insert name
        if pointers.contains name && (← roll 3) == 0 then
          pointers := pointers.erase name
          moves := moves.push ⟨"main", name, none⟩
        else
          let layout ← if (← roll 2) == 0 then pure none else pure (some (Value.str s!"  # comment {← roll 9}\n"))
          let target : Target := ⟨object (← roll 200) "target", layout⟩
          pointers := pointers.insert name target
          moves := moves.push ⟨"main", name, some target⟩
    model := model.filter (!remove.contains ·) ++ add
    let c ← commit log "test" s!"step {step}" #[{ scope := "main", add, remove }] moves
    versions := versions.push (c.hash, c.state.hash, model, pointers)
    if step % 9 == 0 then log ← Log.open path (writable := true)
  discard log.verify
  let reader ← Log.open path
  for (h, _, members', pointers') in versions do
    let c ← commitOf reader h
    check (sameSet (← members reader c "main") members') "read an old version"
    for i in [0:60] do
      let name := s!"pointer/{i}"
      check ((← pointer? reader c "main" name) == pointers'.get? name) "read an old pointer"
  -- Build some states again from nothing, adding their contents in a different order.
  for k in [3, 19, 39, 45, 46, 60, 79] do
    let (_, state, members', pointers') := versions[k]!
    let other ← Log.open (dir / s!"again{k}.pudding") (writable := true)
    let moves := (pointers'.toList.map fun (name, t) => Move.mk "main" name (some t)).toArray.reverse
    let mut c ← commit other "other" "start" #[] (moves.extract 0 1)
    for i in [1:moves.size] do c ← commit other "other" "more" #[] (moves.extract i (i + 1))
    let reversed := members'.reverse
    let half := reversed.size / 2
    c ← commit other "other" "half" #[{ scope := "main", add := reversed.extract 0 half }]
    c ← commit other "other" "rest" #[{ scope := "main", add := reversed.extract half reversed.size }]
    check (c.state.hash == state) s!"equal states have one hash, however they were made ({k})"
    discard other.verify

/-- Returning to an earlier object or state gives the same hash, and stores nothing twice. -/
private def sharing (dir : System.FilePath) : IO Unit := do
  let path := dir / "sharing.pudding"
  let log ← Log.open path (writable := true)
  let a := object 1 "A"
  let b := object 1 "B"
  let first ← commit log "t" "a" #[{ scope := "main", add := #[a] }] #[⟨"main", "it", some ⟨a, none⟩⟩]
  let second ← commit log "t" "b" #[{ scope := "main", add := #[b], remove := #[a] }] #[⟨"main", "it", some ⟨b, none⟩⟩]
  let before ← size path
  let third ← commit log "t" "a" #[{ scope := "main", add := #[a], remove := #[b] }] #[⟨"main", "it", some ⟨a, none⟩⟩]
  check (first.state.hash == third.state.hash && first.state.hash != second.state.hash) "A, B, A gives the first state again"
  check (first.hash != third.hash) "commits still record different histories"
  check ((← size path) - before < 120) "going back stores only a new commit"
  -- One object with two layouts, as two differently formatted files would have.
  let layout := fun (s : String) => some (Value.ctor "Layout" #[("comment", .str s), ("order", .seq #[.int 2, .int 1])])
  let c ← commit log "t" "layouts" #[] #[⟨"main", "file1", some ⟨a, layout "-- one"⟩⟩, ⟨"main", "file2", some ⟨a, layout "/* two */"⟩⟩]
  check ((← pointer? log c "main" "file1") == some ⟨a, layout "-- one"⟩ &&
    (← pointer? log c "main" "file2") == some ⟨a, layout "/* two */"⟩) "each pointer keeps its own layout"
  let hash := fun (name : String) => targetHash? log c "main" name
  check ((← hash "file1").isSome && (← hash "file1") == (← hash "file2") && (← hash "file1") == (← hash "it"))
    "a layout does not affect its object's identity"
  check ((← contains log c "main" (← hash "it").get!)) "pointers and members share objects"
  check ((← pointer? log first "main" "file1").isNone) "older versions keep their own pointers"
  check ((← failure (commit log "t" "x" #[] #[⟨"main", "missing", none⟩])) != "") "delete a missing pointer"
  check ((← failure (commit log "t" "x" #[] #[⟨"main", "it", none⟩, ⟨"main", "it", none⟩])) != "") "repeated pointer"
  -- Long chains of changes must stay exact, and some nodes must use the fallback encoding.
  let mut last := a
  let mut versions := #[]
  for i in [0:60] do
    let next := object 1 s!"change {i}"
    let c ← commit log "t" "edit" #[{ scope := "main", add := #[next], remove := #[last] }]
    versions := versions.push (c.hash, next)
    last := next
  let reader ← Log.open path
  for (h, value) in versions do
    check ((← members reader (← commitOf reader h) "main") == #[value]) "read through fallbacks"
  let counts ← IO.mkRef (0, 0)
  reader.forRecords fun _ record => do
    if let .fallback _ depth .. := record then counts.modify fun (n, d) => (n + 1, max d depth)
  check ((← counts.get).1 ≥ 60 && (← counts.get).2 == maxDepth) s!"fallbacks are used, up to the limit: {← counts.get}"
  discard reader.verify

/-- What is read from disk must be exactly what the definition of a view says. -/
private def views (dir : System.FilePath) : IO Unit := do
  let log ← Log.open (dir / "views.pudding") (writable := true)
  let shared := object 1 "shared"
  let secret := object 2 "secret"
  let target := object 3 "only a pointer's target"
  let layout := Value.ctor "Layout" #[("comment", .str "only a layout")]
  discard <| commit log "t" "1" #[{ scope := "public", add := #[object 1 "old"] }]
  let public' := #[shared, .seq #[shared, .str "x", .int 4], .str "x", .ctor "Wrap" #[("in", .seq #[shared])],
    .str "a member that is a long literal, so it has its own record"]
  let c ← commit log "t" "2" #[{ scope := "public", add := public', remove := #[object 1 "old"] },
    { scope := "private", add := #[secret, shared] }] #[⟨"public", "p", some ⟨target, some layout⟩⟩]
  let same := fun (read expected : View) =>
    let sort := fun (hs : Array Hash) => hs.qsort (· < ·)
    sort (read.objects.map (·.1)) == sort (expected.objects.map (·.1)) &&
    expected.objects.all (fun (h, v) => read.values.get? h == some v && v.hash == h) &&
    read.triples.length == expected.triples.length &&
    (Std.HashSet.ofList read.triples).size == read.triples.length &&
    expected.triples.all (Std.HashSet.ofList read.triples).contains
  let reader ← Log.open (dir / "views.pudding")
  let seen ← View.load reader c (· == "public")
  check (same seen (View.ofValues (public'.push target))) "a view holds exactly the visible objects and triples"
  check (same (← View.load reader c fun _ => true) (View.ofValues (public' ++ #[target, secret]))) "view every scope"
  check ((← View.load reader c fun _ => false).objects.isEmpty) "view no scopes"
  let hidden := #[secret, .str "secret", layout, .str "only a layout", object 1 "old", .str "old"]
  for value in hidden do
    let h := value.hash
    check (!seen.values.contains h && (seen.graph.get.find { parent := h }).isEmpty &&
      (seen.graph.get.find { child := h }).isEmpty) "no lookup reaches a hidden object, a layout or an older version"
  for t in seen.triples do
    for p in [{}, { parent := t.parent }, { edge := t.edge }, { child := t.child }, { parent := t.parent, edge := t.edge },
        { parent := t.parent, child := t.child }, { edge := t.edge, child := t.child }, ⟨t.parent, t.edge, t.child⟩] do
      let p : Graph.Pattern := p
      let found := seen.graph.get.find p
      let expected := seen.triples.filter p.fits
      check (found.length == expected.length && expected.all found.contains) "every combination of known parts"

/-- Random tree edits, with everything that the theorems say about them checked after each one. -/
private def treeEdits [Monad m] (store : Store m) (seed steps : Nat) (named := false) :
    m (List String × Option Hash) := do
  let mut errors := []
  let mut rng := seed
  let mut root : Option Stored := none
  let mut model : List Tree.Entry := []
  let member ← store.putAtom Tree.memberAtom
  -- Pointer names with long shared prefixes, so that the tree skips the digits they share.
  let prefixes := #["row/r", "row/r1", "row/r12", "meta/", "a", "row/r1234567890/"]
  for step in [0:steps] do
    let mut add := []
    let mut remove := []
    let growing := (step / 4) % 2 == 0
    for e in model do
      rng := (rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      if rng / 2 ^ 33 % 10 < (if growing then 1 else 6) then remove := e.key :: remove
    for _ in [0:if growing then 12 else 1] do
      rng := (rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      let value := Value.ctor "P" #[("n", .int (rng / 2 ^ 33 % 90)), ("s", .seq #[.str "a string that gets its own record", .int (-3)])]
      let child ← putValue store value
      let again ← getValue store child.link
      unless again == value && child.hash == value.hash do errors := "a value was not read back exactly" :: errors
      if named then
        let name := prefixes[rng / 2 ^ 40 % prefixes.size]! ++ toString (rng / 2 ^ 20 % 40)
        let edge ← store.putAtom ⟨.pointer, name⟩
        unless add.any fun (e : Tree.Entry) => e.key == Tree.nameKey name do
          add := ⟨edge, child, Tree.nameKey name⟩ :: add
      else
        unless add.any fun (e : Tree.Entry) => e.child.hash == child.hash do
          add := ⟨member, child, Tree.hashKey child.hash⟩ :: add
    root ← Tree.update store root remove add
    model := Tree.edited remove add model
    unless root.map Stored.hash == Tree.rootHash Tree.levels (model.map Tree.Entry.keyed) do
      errors := s!"step {step}: the wrong root hash" :: errors
    let sorted := fun (es : List Tree.Entry) => (es.map Tree.Entry.key).mergeSort
    unless sorted (← Tree.entries store root) == sorted model do errors := "wrong entries" :: errors
    for e in model do
      unless ((← Tree.find? store root e.key).map Tree.Entry.key) == some e.key do errors := "a missing entry" :: errors
    for key in remove do
      unless (← Tree.find? store root key).isSome == model.any (·.key == key) do errors := "a removed entry" :: errors
    if named then
      for pre in prefixes ++ #["", "row/", "row/r12", "row/r123", "row/r19", "b", "row/r1234567890/3"] do
        let digits := NameKey.nameDigits pre
        let expected := model.filter fun e => Tree.prefixed Tree.levels digits e.key
        unless sorted (← Tree.under store root digits) == sorted expected do
          errors := s!"step {step}: the wrong entries under {pre}" :: errors
  return (errors, root.map Stored.hash)

/-- The theorems are about the model, so show that it really runs, and that the log agrees with it. -/
private def models (dir : System.FilePath) : IO Unit := do
  let log ← Log.open (dir / "models.pudding") (writable := true)
  let (errors, expected) ← treeEdits log.store 7 24
  check (errors.isEmpty && expected.isSome) s!"trees in the log: {errors}"
  let (errors, expected) ← treeEdits log.store 9 40 (named := true)
  check (errors.isEmpty && expected.isSome) s!"trees of names in the log: {errors}"
  let exact := fun (s : Model) (h : Hash) =>
    (List.range s.size).find? fun i => (s.objects i).any fun o => o.hash == h
  let plain : Model.Layout := { space := fun _ _ => 0, locate := exact }
  let layouts : List (String × Model.Layout) := [
    ("no gaps", plain),
    ("uneven gaps", { space := fun s _ => s.size % 3, locate := exact }),
    ("an index that misses everything", { space := fun _ _ => 0, locate := fun _ _ => none }),
    ("an index that is always wrong", { space := fun _ _ => 1, locate := fun _ h => some (h % 50) })]
  for (name, layout) in layouts do
    -- Without a working index, copies of a node can differ in their links. That must fail, not give a wrong answer.
    match (treeEdits (Model.store layout) 7 (if name.startsWith "an index" then 1 else 8)) ⟨fun _ => none, 5⟩ with
    | .ok ((errors, root), _) => check (errors.isEmpty && root.isSome) s!"trees in a model with {name}: {errors}"
    | .error e => throw (IO.userError s!"a model with {name} failed: {e}")
  match (treeEdits (Model.store plain) 9 12 (named := true)) ⟨fun _ => none, 5⟩ with
  | .ok ((errors, root), _) => check (errors.isEmpty && root.isSome) s!"trees of names in a model: {errors}"
  | .error e => throw (IO.userError s!"a model with names failed: {e}")
  let ((_, short), _) ← IO.ofExcept <| ((treeEdits (Model.store plain) 7 8) ⟨fun _ => none, 0⟩).mapError IO.userError
  let (_, fromLog) ← treeEdits (← Log.open (dir / "models2.pudding") (writable := true)).store 7 8
  check (short == fromLog) "the model and the log give the same root"
  -- Changing how anything is hashed would break every existing database. This was computed separately, in Python.
  check ((object 1 "one").hash == 88213563915790987644188662472630917392673637297605152317963638832546704476381) s!"a value's hash has changed: {(object 1 "one").hash}"

/-- Make commits, and read everything back after each one. The results should not depend on the store. -/
private def commitRun [Monad m] (store : Store m) (steps : Nat) : m (List String × List Hash) := do
  let mut errors := []
  let mut hashes := []
  let mut rng := 11
  let mut head : Option Commit := none
  let mut live : List Value := []
  let mut names : List (String × Target) := []
  let mut first : Option (Commit × List Value) := none
  for step in [0:steps] do
    let mut remove := []
    let mut add := []
    for v in live do
      rng := (rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      if rng / 2 ^ 33 % 3 == 0 then remove := v :: remove
    for _ in [0:6] do
      rng := (rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      let v := Value.ctor "P" #[("n", .int (rng / 2 ^ 33 % 60))]
      unless live.contains v || add.contains v do add := v :: add
    let mut moves := []
    for (name, _) in names do
      rng := (rng * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      if rng / 2 ^ 33 % 4 == 0 then moves := ⟨"b", name, none⟩ :: moves
    let target : Target := ⟨.int step, if step % 2 == 0 then none else some (.str s!"-- layout {step}")⟩
    let name := s!"a pointer with a long name, number {step}"
    moves := ⟨"b", name, some target⟩ :: moves
    live := live.filter (!remove.contains ·) ++ add
    names := (name, target) :: names.filter fun (n, _) => !moves.any (·.name == n)
    let previous := head.map (·.link)
    let made ← makeCommit store head "author" s!"step {step}" [⟨"a", add.toArray, remove.toArray⟩] moves previous
    let commit ← readCommit store made.link
    unless commit.hash == made.hash && commit.previous == previous && commit.base == previous &&
        commit.author == "author" && commit.message == s!"step {step}" do errors := "commit details" :: errors
    hashes := commit.state.hash :: commit.hash :: hashes
    unless sameSet (← readMembers store commit.state "a").toArray live.toArray do errors := "members" :: errors
    let read ← readPointers store commit.state "b"
    unless read.length == names.length && names.all read.contains do errors := "pointers" :: errors
    for (n, t) in names do
      unless (← readPointer store commit.state "b" n) == some t do errors := "one pointer" :: errors
    for move in moves do
      unless (← readPointer store commit.state "b" move.name) == move.target do errors := "moved pointer" :: errors
    for v in live do unless ← hasMember store commit.state "a" v.hash do errors := "has member" :: errors
    for v in remove do if ← hasMember store commit.state "a" v.hash then errors := "removed member" :: errors
    let objects := (← readObjects store commit.state "b").map Stored.hash
    unless objects.length == names.length && names.all fun (_, t) => objects.contains t.value.hash do
      errors := "objects" :: errors
    head := some commit
    if first.isNone then first := some (commit, live)
  if let some (commit, values) := first then
    unless sameSet (← readMembers store commit.state "a").toArray values.toArray do
      errors := "an old version changed" :: errors
  return (errors, hashes)

private def commits (dir : System.FilePath) : IO Unit := do
  let (errors, expected) ← commitRun (← Log.open (dir / "commits.pudding") (writable := true)).store 6
  check (errors.isEmpty && expected.length == 12) s!"commits in the log: {errors}"
  let exact := fun (s : Model) (h : Hash) =>
    (List.range s.size).find? fun i => (s.objects i).any fun o => o.hash == h
  let ((errors, found), _) ← IO.ofExcept <|
    ((commitRun (Model.store ⟨fun s _ => s.size % 3, exact⟩) 6) ⟨fun _ => none, 5⟩).mapError IO.userError
  check (errors.isEmpty && found == expected) s!"the model and the log make the same commits: {errors}"

/-- Pretend that some different things have equal hashes. Nothing may be changed by mistake. -/
private def collisions (dir : System.FilePath) : IO Unit := do
  let log ← Log.open (dir / "collisions.pudding") (writable := true)
  let same : List Atom := [⟨.str, "a"⟩, ⟨.str, "b"⟩, ⟨.pointer, "a"⟩, ⟨.pointer, "b"⟩]
  let pretend := fun (a : Atom) (h : Hash) => if same.contains a then (if a.kind == .str then 1 else 2) else h
  let store : Store IO := { log.store with
    hash := fun link => do
      let h ← log.hash link
      return match ← log.atom? link with
        | some a => pretend a h
        | none => h
    putAtom := fun a => do
      let stored ← log.putAtom a
      return { stored with hash := pretend a stored.hash } }
  let fails := fun (act : IO (Option Stored)) (reason what : String) => do
    let message ← failure act
    check ((message.splitOn reason).length > 1) s!"{what}: {message}"
  let root ← applyChange store ⟨"s", #[.str "a"], #[]⟩ none
  fails (applyChange store ⟨"s", #[], #[.str "b"]⟩ root) "same hash" "removing one value must not remove another"
  fails (applyChange store ⟨"s", #[.str "b"], #[]⟩ root) "already in scope" "adding one value must not replace another"
  fails (applyChange store ⟨"s", #[.str "a", .str "b"], #[]⟩ none) "repeated" "adding both at once"
  check (← applyChange store ⟨"s", #[], #[.str "a"]⟩ root).isNone "the right value can still be removed"
  let target : Target := ⟨.int 1, none⟩
  let root ← applyMoves store [⟨"s", "a", some target⟩] none
  -- Pointers are placed by name, so a name whose atom has the same hash is still another pointer.
  let some both ← applyMoves store [⟨"s", "b", some target⟩] root | throw (IO.userError "missing tree")
  let state ← putFields store [(⟨.pointers, "s"⟩, both)]
  check ((← readPointer store state "s" "a") == some target && (← readPointer store state "s" "b") == some target)
    "moving one pointer must not move another"
  fails (applyMoves store [⟨"s", "b", none⟩] root) "no pointer named b" "deleting one pointer must not delete another"
  fails (applyMoves store [⟨"s", "a", some target⟩, ⟨"s", "b", some target⟩] none) "repeated" "moving both at once"
  check (← applyMoves store [⟨"s", "a", none⟩] root).isNone "the right pointer can still be deleted"
  -- Give "b" the real hash of "a". Looking up "a" must not find "b".
  let disguise := fun (a : Atom) (h : Hash) => if a == ⟨.pointer, "b"⟩ then atomHash ⟨.pointer, "a"⟩ else h
  let store : Store IO := { log.store with
    hash := fun link => do
      let h ← log.hash link
      return match ← log.atom? link with
        | some a => disguise a h
        | none => h
    putAtom := fun a => do
      let stored ← log.putAtom a
      return { stored with hash := disguise a stored.hash } }
  let some root ← applyMoves store [⟨"s", "b", some target⟩] none | throw (IO.userError "missing tree")
  let state ← putFields store [(⟨.pointers, "s"⟩, root)]
  check (← readPointer store state "s" "a").isNone "looking up one pointer must not find another"
  check ((← readPointers store state "s") == [("b", target)]) "the pointer is listed under its own name"
  -- If two visible values have one hash, loading a view must fail, and not leave one of them out.
  let parent := Value.seq #[.str "child", .int 1]
  let made ← makeCommit log.store none "t" "m" [⟨"s", #[.seq #[.str "a", .str "b"]], #[]⟩, ⟨"t", #[parent], #[]⟩,
    ⟨"u", #[.str "a"], #[]⟩, ⟨"v", #[.str "b"], #[]⟩] [] none
  let commit ← readCommit log.store made.link
  let load := fun (change : Atom → Hash → Hash) (scopes : List String) =>
    let store : Store IO := { log.store with
      hash := fun link => do
        let h ← log.hash link
        return match ← log.atom? link with
          | some a => change a h
          | none => h }
    loadState store commit.state scopes.contains
  let clash := fun (change : Atom → Hash → Hash) (scopes : List String) (what : String) => do
    let message ← failure (load change scopes)
    check ((message.splitOn "same hash").length > 1) s!"{what}: {message}"
  check ((← load (fun _ h => h) ["s", "t", "u", "v"]).objects.size == 6) "a view with no clashes"
  clash pretend ["s"] "two children with one hash"
  clash pretend ["u", "v"] "two objects with one hash, in different scopes"
  clash (fun a h => if a == ⟨.str, "child"⟩ then parent.hash else h) ["t"] "a value with its child's hash"
  check ((← load pretend ["u"]).objects.size == 1) "a hidden value cannot clash"

/-- Compare SHA-256 with published results, and with a separate implementation for every padding length. -/
private def sha : IO Unit := do
  for (text, expected) in [
    ("", 102987336249554097029535212322581322789799900648198034993379397001115665086549),
    ("abc", 84342368487090800366523834928142263660104883695016514377462985829716817089965),
    ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 16533122207477069341668099752125637525043274373652441057433006174010909329089)] do
    check (sha256 text.toUTF8 == expected) s!"SHA-256 of {text}"
  check (sha256 (String.ofList (List.replicate 1000000 'a')).toUTF8 ==
    93076498213995160847154392260677555318796049884509839130182319211477585702096) "SHA-256 of a million letters"
  for n in [0:300] do
    let bytes := ByteArray.mk ((Array.range n).map fun i => ((i * 31 + n) * 2654435761 / 65536).toUInt8)
    check (Sha256.hash bytes == Leancrypto.Sha256.hash bytes) s!"SHA-256 of {n} bytes"

private def copy (source target : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile target (← IO.FS.readBinFile source)

private def crashes (dir : System.FilePath) : IO Unit := do
  let path := dir / "crash.pudding"
  let index := path.addExtension "index"
  let one := (Array.range 60).map (object · "one")
  let two := (Array.range 60).map (object · "two")
  let log ← Log.open path (writable := true)
  let c1 ← commit log "t" "one" #[{ scope := "main", add := one }]
  let file1 ← IO.FS.readBinFile path
  let index1 ← IO.FS.readBinFile index
  let c2 ← commit log "t" "two" #[{ scope := "main", add := two, remove := one }]
  let file2 ← IO.FS.readBinFile path
  let index2 ← IO.FS.readBinFile index
  let page := 4096
  let sameAs := fun (file : ByteArray) (idx : Option ByteArray) (expected : Commit) (values : Array Value) (what : String) => do
    IO.FS.writeBinFile path file
    match idx with
    | some bytes => IO.FS.writeBinFile index bytes
    | none => if ← index.pathExists then IO.FS.removeFile index
    let reader ← Log.open path
    let some c ← head? reader | throw (IO.userError "missing commit")
    check (c.hash == expected.hash && sameSet (← members reader c "main") values) s!"{what}: read"
    -- Commit again, then check the whole file, including that nothing is stored twice.
    let writer ← Log.open path (writable := true)
    let next := values.map fun v => Value.ctor "Again" #[("value", v)]
    let c ← commit writer "t" "after" #[{ scope := "main", add := next, remove := values }]
    check (sameSet (← members writer c "main") next) s!"{what}: commit"
    let back ← commit writer "t" "back" #[{ scope := "main", add := values, remove := next }]
    check (back.state.hash == expected.state.hash) s!"{what}: same state"
    discard writer.verify
    discard (← Log.open path).verify
  sameAs file2 (some index2) c2 two "no crash"
  -- Crash before the new version is recorded: its data is in the file but unused.
  let secondTip := file2.extract page (2 * page)
  let firstTips := file1.extract page (3 * page)
  let unused := file2.extract 0 page ++ firstTips ++ file2.extract (3 * page) file2.size
  sameAs unused (some index1) c1 one "data written, version not recorded"
  for cut in [1, 100, 5000] do
    let stop := min file2.size (file1.size + cut)
    sameAs (file1.extract 0 page ++ firstTips ++ file2.extract (3 * page) stop) (some index1) c1 one "data partly written"
  sameAs (file1 ++ ByteArray.mk (Array.replicate 9999 0xFF)) (some index1) c1 one "garbage after the end"
  -- The second commit's record is in page 1, because the first uses page 2.
  for position in [0, 8, 20, 40, 70, 95] do
    let damaged := file2.set! (page + position) (file2.get! (page + position) ^^^ 0x55)
    sameAs damaged (some index1) c1 one s!"new version record damaged at byte {position}"
  check (secondTip != file1.extract page (2 * page)) "the second commit should use page 1"
  -- Crash after the new version is recorded, but before the index is finished.
  sameAs file2 (some index1) c2 two "old index"
  sameAs file2 none c2 two "missing index"
  sameAs file2 (some (index2.extract 0 500)) c2 two "index cut short"
  sameAs file2 (some (ByteArray.mk (Array.replicate 300 7))) c2 two "damaged index"
  sameAs file1 (some index2) c1 one "older file restored with a newer index"
  -- Real damage must be reported, and never treated as an empty or older database.
  let both := (file2.set! (page + 8) 99).set! (2 * page + 8) 99
  IO.FS.writeBinFile path both
  check ((← failure (Log.open path)) != "" && (← failure (Log.open path (writable := true))) != "") "both records damaged"
  check ((← IO.FS.readBinFile path) == both) "opening a damaged file does not change it"
  IO.FS.writeBinFile path (file2.extract 0 (file2.size - 10))
  check ((← failure (Log.open path)) != "") "committed data is missing"
  IO.FS.writeBinFile path "not a database".toUTF8
  check ((← failure (Log.open path (writable := true))) != "") "a different kind of file"
  let mut caught := 0
  let mut tried := 0
  let mut at' := dataStart
  while at' < file2.size do
    IO.FS.writeBinFile path (file2.set! at' (file2.get! at' ^^^ 1))
    tried := tried + 1
    if (← failure do discard (← Log.open path).verify) != "" then caught := caught + 1
    at' := at' + 37
  check (caught == tried) s!"verify must catch every changed byte: {caught} of {tried}"
  copy (dir / "sharing.pudding") path

/-- Readers need no lock, and each keeps the version it opened. -/
private def readers (dir : System.FilePath) : IO Unit := do
  let path := dir / "readers.pudding"
  let log ← Log.open path (writable := true)
  let mut current := (Array.range 40).map (object · "start")
  let c ← commit log "t" "start" #[{ scope := "main", add := current }]
  let early ← Log.open path
  let start := current
  let stop ← IO.mkRef false
  let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut n := 0
    repeat
      let reader ← Log.open path
      let some c ← head? reader | throw (IO.userError "missing commit")
      let values ← members reader c "main"
      let titles := values.filterMap fun v => match v with
        | .ctor _ args => (args.find? (·.1 == "title")).map Prod.snd
        | _ => none
      check (values.size == 40 && titles.all (· == titles[0]!)) "a reader saw parts of two versions"
      n := n + 1
      if ← stop.get then break
    return n
  for i in [0:30] do
    let next := (Array.range 40).map (object · s!"version {i}")
    discard <| commit log "t" "next" #[{ scope := "main", add := next, remove := current }]
    current := next
  stop.set true
  for task in tasks do check ((← IO.ofExcept task.get) > 0) "readers ran"
  check (sameSet (← members early c "main") start && (← head? early).any (·.hash == c.hash)) "an open reader keeps its version"

/-- Pointers are placed by name: listing under a prefix gives exactly the names that start with it, and
equal contents still have one hash however they were written. -/
private def prefixes (dir : System.FilePath) : IO Unit := do
  let log ← Log.open (dir / "prefixes.pudding") (writable := true)
  let names := (List.range 60).map (fun i => s!"row/{i}") ++ (List.range 25).map (fun i => s!"meta/{i}") ++
    ["files/core/A.lean", "files/core/B.lean", "files/docs/index.md", "row", "rows", "r", "", "é/ü", "日本/語"] ++
    (List.range 20).map (fun i => s!"files/core/deep/{String.ofList (List.replicate 40 'x')}/{i}")
  let move := fun (name : String) => ({ scope := "s", name, target := some ⟨.str name, none⟩ } : Move)
  let c ← commit log "me" "names" #[] (names.toArray.map move)
  for pre in ["", "row/", "row", "r", "meta/1", "files/", "files/core/", "files/core/deep/", "é", "日本/", "zzz", "row/59"] do
    let got := (← pointersUnder log c "s" pre).map (·.1)
    let want := (names.filter (·.startsWith pre)).toArray.qsort (· < ·)
    check (got == want) s!"names under {repr pre}: {got.size} instead of {want.size}"
  check (← pointersUnder log c "s" (String.ofList [Char.ofNat 0])).isEmpty "a prefix no name can have"
  check (← pointersUnder log c "s" (String.ofList (List.replicate 300 'a'))).isEmpty "a prefix longer than any name"
  check ((← readPointer log.store c.state "s" "files/core/A.lean") == some ⟨.str "files/core/A.lean", none⟩) "one pointer"
  -- Names that cannot be keys are refused.
  let refused := fun (name : String) => do
    let message ← failure (commit log "me" "x" #[] #[move name])
    return (message.splitOn "no zero byte").length > 1
  check (← refused (String.ofList (List.replicate 257 'a'))) "a long name"
  check (← refused "a\x00b") "a zero byte"
  -- The same pointers written in another order, over several commits, give the same state.
  let other ← Log.open (dir / "prefixes2.pudding") (writable := true)
  let half := names.length / 2
  discard <| commit other "me" "late half" #[] ((names.drop half).reverse.toArray.map move)
  let c2 ← commit other "me" "early half" #[] ((names.take half).toArray.map move)
  check (c2.state.hash == c.state.hash) "equal pointers have one hash"
  -- An older file is refused, not misread.
  for magic in [0x5055444400000004, 0x5055444400000005] do
    let old := dir / "old.pudding"
    IO.FS.writeBinFile old (putWord (putWord .empty magic) 1 ++ ByteArray.mk (Array.replicate (3 * 4096) 0))
    check (((← failure (Log.open old)).splitOn "Run `pudding migrate`").length > 1) s!"an older file, {magic}"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  sha
  basics dir
  randomEdits dir
  sharing dir
  views dir
  models dir
  commits dir
  collisions dir
  prefixes dir
  crashes dir
  readers dir
  IO.println "All storage checks passed."
