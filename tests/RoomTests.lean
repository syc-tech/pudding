import PuddingCore.Room
import PuddingCore.Markdown
open Pudding PuddingDB PuddingDB.History

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

/-- A simulated browser: its site, and the edits of each row as it has seen them. -/
structure Client where
  site : Nat
  seq : Nat := 0
  rows : Std.HashMap String (List Text.Edit) := {}
  pending : Array Wire.Change := #[]

def Client.text (c : Client) (row : String) : String := Text.text ((c.rows.get? row).getD [])

def Client.type (c : Client) (row : String) (index : Nat) (s : String) : Client :=
  let edits := (c.rows.get? row).getD []
  let new := Text.typeAt edits c.site index s
  { c with rows := c.rows.insert row (edits ++ new),
           pending := c.pending.push { kind := some (.text { row, edits := Wire.ofEdits new }) } }

def Client.delete (c : Client) (row : String) (index count : Nat) : Client :=
  let edits := (c.rows.get? row).getD []
  let new := Text.deleteAt edits index count
  { c with rows := c.rows.insert row (edits ++ new),
           pending := c.pending.push { kind := some (.text { row, edits := Wire.ofEdits new }) } }

def Client.add (c : Client) (id parent : String) (rank : List Nat) (name : Option String := none) : Client :=
  { c with rows := c.rows.insert id [],
           pending := c.pending.push { kind := some (.add { id, parent, rank := rank.toArray.map (·.toUInt64), name }) } }

def Client.flush (c : Client) : Client × Wire.Submit :=
  ({ c with seq := c.seq + 1, pending := #[] }, { site := c.site.toUInt64, seq := (c.seq + 1).toUInt64, changes := c.pending })

/-- Apply the events another browser's changes caused. -/
def Client.receive (c : Client) (events : Array Wire.Event) : IO Client := do
  let mut c := c
  for e in events do
    if let some (.applied a) := e.kind then
      if a.site.toNat == c.site then continue
      for ch in a.changes do
        match ch.kind with
        | some (.add p) => c := { c with rows := c.rows.insert p.id ((c.rows.get? p.id).getD []) }
        | some (.text t) =>
          let edits ← IO.ofExcept (Wire.toEdits t.edits)
          c := { c with rows := c.rows.insert t.row ((c.rows.get? t.row).getD [] ++ edits) }
        | _ => pure ()
  return c

/-- Edit a notebook as a user, with the permission the accounts give them now. -/
def submitAs (root : System.FilePath) (room : Room.Room) (now : Nat) (s : Wire.Submit) (user : String) : IO Room.Room :=
  Auth.reading root fun _ c => do
    let some permission := c.write? user room.notebook | throw (IO.userError s!"{user} may not edit {room.notebook}")
    return Room.submit room now s permission

def shareAs (root : System.FilePath) (room : Room.Room) (user : String) (action : Room.ShareAction) :
    IO (Room.Room × Option String) :=
  Auth.reading root fun _ c => do
    let some permission := c.write? user room.notebook | return (room, some "may not edit")
    Room.share root room permission action

/-- Whether a fenced code block, at any depth, has the marker. -/
partial def inFence (marker : String) : MD4Lean.Block → Bool
  | .code _ _ (some _) xs => (String.join xs.toList).contains marker
  | .blockquote xs => xs.any (inFence marker)
  | .ul _ _ items | .ol _ _ _ items => items.any fun li => li.contents.any (inFence marker)
  | _ => false

/-- Random edit histories, with the text Lean computes, for `tests/text_check.mjs` to replay in the
browser's version. Also positions among siblings. -/
def textCases (path : System.FilePath) : IO Unit := do
  let mut cases := #[]
  let mut seed := 5
  let next := fun (s : Nat) => (s * 1103515245 + 12345) % 2147483648
  for _ in [0:40] do
    let mut edits : List Text.Edit := []
    let mut sent : Array Lean.Json := #[]
    for step in [0:60] do
      seed := next seed
      let site := 1 + seed % 3
      seed := next seed
      let size := (Text.text edits).length
      let new := if seed % 3 == 0 && size > 0 then Text.deleteAt edits (seed % size) (1 + seed % 2)
        else Text.typeAt edits site (seed % (size + 1)) (if step % 7 == 0 then "αβ" else toString (step % 10))
      edits := edits ++ new
      for e in Wire.ofEdits new do
        sent := sent.push (match e.kind with
          | some (.insert i) => Lean.Json.mkObj [("insert", Lean.Json.mkObj ([
              ("id", Lean.Json.mkObj [("clock", i.id.get!.clock.toNat), ("site", i.id.get!.site.toNat)]),
              ("text", i.text)] ++ (i.after.map fun a => [("after", Lean.Json.mkObj [("clock", a.clock.toNat), ("site", a.site.toNat)])]).getD []))]
          | some (.delete d) => Lean.Json.mkObj [("delete", Lean.Json.mkObj [("clock", d.clock.toNat), ("site", d.site.toNat)])]
          | none => .null)
    cases := cases.push (Lean.Json.mkObj [("edits", Lean.Json.arr sent), ("text", Text.text edits)])
  let mut ranks := #[]
  let mut order : Array (List Nat) := #[]
  for _ in [0:300] do
    seed := next seed
    let i := seed % (order.size + 1)
    let lo := if i == 0 then [] else order[i - 1]!
    let hi := order[i]?
    let r := Rank.between lo hi
    ranks := ranks.push (Lean.Json.mkObj [("lo", Lean.toJson lo), ("hi", Lean.toJson hi), ("rank", Lean.toJson r)])
    order := order.insertIdx! i r
  -- Rows made of lines that may open or close a code block, and whether MD4C puts a line typed after the
  -- row inside a code block. `openFence` does not follow lists or quotes, so the rows have none.
  let lines := #["```", "````", "~~~", "~~~~~", "``` lean", "```penrose", "``` a`b", "~~~ a`b", "   ```",
    "    ```", "\t```", " \t```", "``", "```  ", "```\t", "```` x", "``` ```", "~~~ ~", " ~~~", "  ~~~~",
    "text", "", "  ", "# head", "    indented", "$x$", "$$", "é ✓", "***", "---", "| a | b |", "<div>", "[[child]]"]
  let marker := "zqmarker"
  let mut fences := #[]
  for _ in [0:5000] do
    seed := next seed
    let mut row := #[]
    for _ in [0:seed % 9] do
      seed := next seed
      row := row.push lines[seed % lines.size]!
    let text := "\n".intercalate row.toList
    let flags := MD4Lean.MD_DIALECT_GITHUB ||| MD4Lean.MD_FLAG_NOHTML ||| MD4Lean.MD_FLAG_LATEXMATHSPANS |||
      MD4Lean.MD_FLAG_WIKILINKS
    let some doc := MD4Lean.parse (text ++ "\n" ++ marker) flags | throw (IO.userError s!"cannot parse {text}")
    let inCode := doc.blocks.any (inFence marker)
    fences := fences.push (Lean.Json.mkObj [("text", text), ("open", inCode)])
  IO.FS.writeFile path (Lean.Json.mkObj [("texts", Lean.Json.arr cases), ("ranks", Lean.Json.arr ranks),
    ("fences", Lean.Json.arr fences)]).compress

/-- The accounts' own database: its history, what it does not keep, and moving accounts into it. -/
def accountTests (root : System.FilePath) (adaId boToken : String) : IO Unit := do
  -- The accounts are a database of their own, whose history says who did what.
  let log ← PuddingDB.Log.Log.open (Auth.accountsPath root)
  let mut said := #[]
  let mut next ← PuddingDB.Repo.head? log
  while true do
    let some commit := next | break
    said := said.push commit.message
    next ← commit.previous.mapM (PuddingDB.Repo.getCommit log)
  for line in ["Added ada as an editor", "bo signed in", "bo made the group club",
      "bo proposed adding ada to club",
      "ada approved adding ada to club, so ada joined club, as bo and ada agreed", "ada left club"] do
    check (said.contains line) s!"the accounts' history says: {line}"
  check ((← Auth.login root "bo" "not the password at all") matches .denied) "a wrong password"
  check (← PuddingDB.Repo.head? log).isSome "reopened"
  let log ← PuddingDB.Log.Log.open (Auth.accountsPath root)
  check (((← PuddingDB.Repo.head? log).map (·.message)) == some "A sign-in as bo failed") "and the failure is recorded"
  -- It keeps no secrets: no password verifier, and no session ID, which is in the token.
  let bytes ← IO.FS.readBinFile (Auth.accountsPath root)
  let raw := bytes.toList
  let contains := fun (needle : String) =>
    let n := needle.toUTF8.toList
    (List.range (raw.length + 1 - n.length)).any fun i => (raw.drop i).take n.length == n
  check (contains "root-admin") "logins are in the history"
  for account in (← Auth.load root).accounts do
    let v := account.argon2idV1
    check (!v.digest.isEmpty && !contains v.digest && !contains v.salt) s!"{account.user.login}'s verifier is not in the history"
  -- Each account has a signing key. Its public half is in the history, and its private half is not.
  for account in (← Auth.load root).accounts do
    let some key := account.key | throw (IO.userError s!"{account.user.login} has no signing key")
    check (contains key.public && !contains key.secret) s!"only the public half of {account.user.login}'s key is in the history"
  let agreed := "what was agreed".toUTF8
  let some signature ← Auth.signAs root adaId "pudding.test" agreed | throw (IO.userError "Ada signs")
  let some (adaKey, adaKeyId) ← Auth.keyOf root "ada" | throw (IO.userError "Ada has a key")
  let some (boKey, _) ← Auth.keyOf root "bo" | throw (IO.userError "Bo has a key")
  check (← Pudding.Signing.verify adaKey "pudding.test" agreed signature) "an account's signature verifies"
  check (!(← Pudding.Signing.verify adaKey "pudding.other" agreed signature)) "only for the purpose it was made for"
  check (!(← Pudding.Signing.verify adaKey "pudding.test" "something else".toUTF8 signature)) "only for the message it was made for"
  check (!(← Pudding.Signing.verify boKey "pudding.test" agreed signature)) "and only with the signer's key"
  check (adaKeyId.length == 64 && adaKeyId == Pudding.Signing.identityId adaKey) "a key's ID is the hash of its public text"
  let jti := ((boToken.splitOn ".")[1]?.bind fun part => do
    let json ← (String.fromUTF8? (← Leancrypto.Codec.Base64Url.decodeString part)).bind (Lean.Json.parse · |>.toOption)
    (json.getObjValAs? String "jti").toOption).getD ""
  check (!jti.isEmpty && !contains jti && contains (Auth.sessionKey jti)) "a session is kept only as its ID's hash"
  -- A grant: the site refuses it, the database socket takes it with its limits, and it is not renewed.
  let some bo ← Auth.authenticate root boToken | throw (IO.userError "Bo is signed in")
  let some grant ← Auth.grant root bo { read := some #["data"], ops := some #["query"] } 600
    | throw (IO.userError "a grant")
  check (← Auth.authenticate root grant).isNone "the site refuses a grant"
  let some limited ← Auth.authenticate root grant (database := true) | throw (IO.userError "the socket takes it")
  check (limited.limits.read == some #["data"] && limited.limits.write.isNone) "with its limits"
  check (← Auth.refresh root limited).isNone "a grant is not renewed"
  check ((← Auth.authenticate root boToken (database := true)).any (·.limits == {})) "a session has no limits"
  let log ← PuddingDB.Log.Log.open (Auth.accountsPath root)
  check (((← PuddingDB.Repo.head? log).map (·.message)).any (·.startsWith "bo made a grant for 600 seconds that reads data"))
    "the grant is recorded"
  -- A grant whose parent has ended ends too, session and all, so it cannot pass for a plain session.
  let session := fun (key : String) => ({ id := key, user := "u", expires := 1 } : Auth.Session)
  let sessions := #[session "plain", session "child", session "grandchild"]
  let grants : Array Auth.Grant := #[⟨"child", {}, "gone"⟩, ⟨"grandchild", {}, "child"⟩]
  let old : Auth.State := { sessions, grants }
  check (old.prune.sessions.map (·.id) == #["plain"] && old.prune.grants.isEmpty) "grants end with their parent"
  -- Accounts kept in accounts.json, as before, are moved by `pudding migrate`.
  IO.FS.withTempDir fun old => do
    let dir := old / ".pudding" / "auth"
    IO.FS.createDirAll dir
    IO.FS.writeBinFile (dir / "signing.key") (← IO.FS.readBinFile (root / ".pudding" / "auth" / "signing.key"))
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    let current ← Auth.load root
    -- Accounts from then have no signing keys.
    let legacy : Auth.State := { current with accounts := current.accounts.map ({ · with key := none }),
                                              sessions := #[⟨"raw-session-id", adaId, now + 600⟩], failures := #[] }
    IO.FS.writeFile (dir / "accounts.json") (Lean.toJson legacy).compress
    check ((← (Auth.login old "ada" "a long enough password").toBaseIO) matches .error _) "old accounts are not read as if there were none"
    check ((← Auth.migrate old) == some legacy.accounts.size) "migrated"
    check (!(← (dir / "accounts.json").pathExists) && (← (dir / "accounts.json.migrated").pathExists)) "the old file is kept aside"
    let moved ← Auth.load old
    check (moved.groups.map (·.name) == legacy.groups.map (·.name)) "groups moved"
    check (moved.sessions.map (·.id) == #[Auth.sessionKey "raw-session-id"]) "sessions moved, as hashes"
    let signedIn := match ← Auth.login old "ada" "a long enough password" with
      | .success .. => true
      | _ => false
    check signedIn "passwords still work"
    check ((← Auth.keyOf old "ada").isSome && (← Auth.keyOf old "bo").isNone) "an older account gets its signing key when it signs in"
    let oldLog ← PuddingDB.Log.Log.open (Auth.accountsPath old)
    check (((← PuddingDB.Repo.head? oldLog).map (·.message)) == some "ada signed in, and was given a signing key") "which the history says"
    check ((← Auth.migrate old) == none) "a second migration does nothing"

private def principal (root : System.FilePath) (login : String) : IO Auth.Principal := do
  let .success _ token ← Auth.login root login "a long enough password" | throw (IO.userError s!"{login} signs in")
  let some p ← Auth.authenticate root token | throw (IO.userError s!"{login} is signed in")
  return p

private def membersOf (root : System.FilePath) (group : String) : IO (List String) := do
  let some g := (← Auth.groups root).find? (·.name == group) | return []
  g.members.toList.mapM (Auth.loginOf root)

/-- Groups change only when everyone affected agrees. -/
def groupTests (root : System.FilePath) : IO Unit := do
  for login in ["gm1", "gm2", "gm3", "gm4"] do discard <| Auth.addUser root login .reader "a long enough password"
  let a ← principal root "gm1"
  let b ← principal root "gm2"
  let c ← principal root "gm3"
  let d ← principal root "gm4"
  check ((← Auth.createGroup root a "band").isOk) "a group of one"
  -- With one member, adding someone needs only the one added.
  check ((← Auth.propose root a "band" #[(true, "gm2")]) matches .ok false) "gm1 proposes gm2"
  let pending := fun (group : String) => do
    let some (p, _, waiting) := (← Auth.openProposals root).find? (·.1.group == group) | throw (IO.userError "no proposal")
    let logins ← waiting.toList.mapM (Auth.loginOf root)
    return (p, logins)
  let (p1, waiting) ← pending "band"
  check (waiting == ["gm2"]) s!"it waits only for gm2: {waiting}"
  check ((← Auth.approve root c p1.id) matches .error _) "someone it does not ask cannot approve"
  check ((← Auth.approve root b p1.id) matches .ok (some _)) "gm2 agrees"
  check ((← membersOf root "band") == ["gm1", "gm2"]) "gm2 is in"
  -- Someone outside may ask to join; every member must agree, and the asker already has.
  check ((← Auth.propose root c "band" #[(false, "gm1")]) matches .error _) "an outsider cannot propose removing anyone"
  check ((← Auth.propose root c "band" #[(true, "gm3")]) matches .ok false) "gm3 asks to join"
  let (p2, waiting) ← pending "band"
  check (waiting == ["gm1", "gm2"]) s!"both members must agree: {waiting}"
  check ((← Auth.approve root a p2.id) matches .ok none) "one approval is not enough"
  -- Someone who joins while a proposal is open must agree to it too.
  check ((← Auth.propose root b "band" #[(true, "gm4")]) matches .ok false) "gm2 proposes gm4"
  let some (p3, _, _) := (← Auth.openProposals root).find? fun (p, _, _) => p.steps == #[.add d.user.id]
    | throw (IO.userError "gm4's proposal")
  discard <| Auth.approve root a p3.id
  check ((← Auth.approve root d p3.id) matches .ok (some _)) "gm4 joins"
  let (_, waiting) ← pending "band"
  check (waiting == ["gm2", "gm4"]) s!"gm4 is now asked about gm3 too: {waiting}"
  check ((← Auth.decline root d p2.id).isOk) "gm4 declines"
  check ((← Auth.openProposals root).all (·.1.id != p2.id)) "a decline closes it"
  check (!(← membersOf root "band").contains "gm3") "so gm3 is not in"
  -- Nobody is removed. Members who want to go on without someone fork the group under a new name, and
  -- everyone in the fork must agree; the one left out is not asked, and keeps the group as it was.
  check ((← Auth.propose root a "band" #[(false, "gm4")]) matches .error _) "nobody is removed in place"
  check ((← Auth.propose root a "band" #[(false, "gm4")] (fork := some "gm2")) matches .error _) "a fork needs a free name"
  check ((← Auth.propose root a "band" #[(false, "gm4")] (fork := some "band2")) matches .ok false) "gm1 proposes a fork without gm4"
  let some (p4, _, waiting) := (← Auth.openProposals root).find? (·.1.fork == some "band2") | throw (IO.userError "fork")
  let waiting ← waiting.toList.mapM (Auth.loginOf root)
  check (waiting == ["gm2"]) s!"the fork waits only for those in it: {waiting}"
  check ((← Auth.approve root d p4.id) matches .error _) "the one left out has no say over it"
  check ((← Auth.approve root b p4.id) matches .ok (some _)) "gm2 agrees"
  check ((← membersOf root "band2") == ["gm1", "gm2"]) "the fork is the two of them"
  let log ← PuddingDB.Log.Log.open (Auth.accountsPath root)
  check (((← PuddingDB.Repo.head? log).map (·.message)) ==
    some "gm2 approved forking band as band2 without gm4, so gm1 and gm2 forked band as band2") "the fork is recorded"
  check ((← membersOf root "band") == ["gm1", "gm2", "gm4"]) "and band is as it was"
  -- One member cannot take a group from the rest: alone, they only make a group of their own.
  check ((← Auth.propose root a "band" #[(false, "gm2"), (false, "gm4")] (fork := some "solo")) matches .ok true) "a fork of one"
  check ((← membersOf root "band") == ["gm1", "gm2", "gm4"] && (← membersOf root "solo") == ["gm1"]) "band keeps everyone"
  check ((← Auth.propose root a "band" #[(false, "gm1")] (fork := some "nope")) matches .error _) "a fork must include its proposer"
  -- Leaving needs no one.
  check ((← Auth.leave root d "band").isOk) "gm4 leaves"
  check ((← membersOf root "band") == ["gm1", "gm2"]) "gone at once"
  -- An administrator has no say over a group they are not in.
  let admin ← principal root "root-admin"
  check ((← Auth.propose root admin "band" #[(true, "gm3")]) matches .error _) "an administrator cannot add anyone..."
  check ((← Auth.propose root admin "band" #[(true, "root-admin")]) matches .ok false) "...only ask to join"
  check ((← Auth.propose root admin "band" #[(false, "gm1")] (fork := some "taken")) matches .error _) "...and cannot fork it"
  -- Groups kept with owners are read as plain members.
  let old := PuddingDB.Value.make "Pudding.Auth.Group.mk"
    #[("name", .str "old"), ("owners", .seq #[.str "x"]), ("members", .seq #[.str "x", .str "y"])]
  check (match Auth.decodeGroup old with | .ok g => g == ⟨"old", #["x", "y"]⟩ | .error _ => false) "an old group's owners become members"

/-- One rule decides every write and read, through the site or the socket. -/
def placeTests (root : System.FilePath) : IO Unit := do
  let w := fun scope name => Auth.writersOf ⟨scope, name⟩
  check (w "public" (some "ada/x.html") == .space "ada" && w "public" (some "about.html") == .space "") "pages"
  check (w "public" none == .site) "the public scope's members are the site's"
  check (w "notes/ada/n" (some "row/r1") == .notebook "ada/n" && w "notes/ideas" (some "row/a") == .notebook "ideas") "rows"
  check (w "notes/ada/n" (some "meta/proposal") == .protocol && w "notes/ada/n" none == .protocol) "sharing state"
  check (w "notes/a/b/c" (some "row/x") == .site && w "files" (some "x") == .site && w "rules" none == .site) "the rest"
  check (Auth.readersOf "public" == .everyone && Auth.readersOf "notes/ada/n" == .notebook "ada/n" && Auth.readersOf "data" == .site) "readers"
  let ada ← principal root "ada"
  let admin ← principal root "root-admin"
  let gm1 ← principal root "gm1"
  let may := fun (p : Auth.Principal) (place : Auth.Place) =>
    Auth.reading root fun _ c => pure (c.mayCommit p.user.id {} [place])
  discard <| Auth.setSocketOpen root "local:user" true
  check (← may ada ⟨"notes/ada/n", some "row/1"⟩) "Ada writes her notebook's rows"
  check (!(← may ada ⟨"notes/ada/n", some "meta/proposal"⟩)) "but nobody writes its approvals directly"
  check (!(← may admin ⟨"notes/ada/n", some "meta/proposal"⟩)) "not even an administrator"
  check (← may gm1 ⟨"public", some "gm1/page.html"⟩) "a reader writes pages in their own namespace"
  check (!(← may gm1 ⟨"notes/gm1/n", some "row/1"⟩)) "but not notebook rows"
  -- The site and the socket agree: an administrator writes neither into Ada's namespace.
  check (!(← may admin ⟨"public", some "ada/x.html"⟩)) "the socket refuses an administrator /ada"
  check (← Auth.reading root fun _ c => pure (c.publish? admin.user.id "ada").isNone) "and so does the site"
  check (← may admin ⟨"public", some "about.html"⟩) "the site's own addresses are administrators'"
  check (!(← Auth.reading root fun _ c => pure (c.mayCommit admin.user.id {} []))) "a change must land somewhere"
  -- The socket is the administrators'. They may open it to everyone, who then get what the rule allows.
  discard <| Auth.setSocketOpen root "local:user" false
  let scopes := #["public", "notes/ada/n", "notes/club/plans", "notes/ideas", "data"]
  let readable := fun (p : Auth.Principal) => Auth.reading root fun _ c => pure (scopes.filter (c.visible p.user.id {}))
  check ((← readable ada).isEmpty && (← readable admin) == scopes) "closed: only administrators"
  check (!(← may ada ⟨"notes/ada/n", some "row/2"⟩)) "and only administrators commit"
  check ((← Auth.setSocketOpen root "ada" true (admin := some ada.user.id)) matches .error _) "only administrators open it"
  check ((← Auth.setSocketOpen root "root-admin" true (admin := some admin.user.id)).isOk) "opened"
  check ((← readable ada) == #["public", "notes/ada/n", "notes/ideas"]) s!"Ada reads what she may open on the site: {← readable ada}"
  check ((← readable gm1) == #["public", "notes/ideas"]) "and a reader what she may"
  check (← may ada ⟨"notes/ada/n", some "row/2"⟩) "Ada writes her rows"
  check ((← Auth.setSocketOpen root "local:user" false).isOk && (← readable ada).isEmpty) "closed again"

def main : IO Unit := IO.FS.withTempDir fun root => do
  textCases (root / "text-cases.json")
  let node ← IO.Process.output { cmd := "node", args := #["tests/text_check.mjs", (root / "text-cases.json").toString] }
  check (node.exitCode == 0) s!"the browser's text code disagrees with Lean: {node.stderr}{node.stdout}"
  IO.print node.stdout
  -- Ada and Bo edit through browsers A and B.
  let ada ← Auth.addUser root "ada" .editor "a long enough password"
  let bo ← Auth.addUser root "bo" .editor "a long enough password"
  let mut room ← Room.load root "ideas"
  check room.rows.isEmpty "a new notebook is empty"
  let mut a : Client := { site := 1 }
  let mut b : Client := { site := 2 }
  -- A adds two rows; B sees them.
  a := (a.add "intro" "" [1]).add "proof" "intro" [1] (some "proof")
  a := a.type "intro" 0 "Claim: [[proof]]"
  let (a1, s) := a.flush; a := a1
  let start := room.events.size
  room ← submitAs root room 0 s ada.id
  b ← b.receive (room.events.extract start room.events.size)
  check (b.text "intro" == "Claim: [[proof]]") "B sees A's row"
  -- Both type in the same row at once, then see each other's edits.
  a := a.type "intro" 0 "First "
  b := b.type "intro" 16 " by induction"
  b := b.delete "intro" 0 1
  let (a2, sa) := a.flush; a := a2
  let (b2, sb) := b.flush; b := b2
  let start := room.events.size
  room ← submitAs root room 10 sa ada.id
  room ← submitAs root room 20 sb bo.id
  let new := room.events.extract start room.events.size
  a ← a.receive new
  b ← b.receive new
  let live := (room.rows.get? "intro").get!.text
  check (a.text "intro" == live && b.text "intro" == live) s!"everyone agrees: {a.text "intro"} / {b.text "intro"} / {live}"
  check (live == "First laim: [[proof]] by induction") s!"both edits are kept: {live}"
  -- The row's parsed body was sent again as blocks.
  check (new.any fun e => match e.kind with | some (.rendered r) => r.row == "intro" | _ => false) "rendered"
  -- A move into its own child is refused, and nothing in that submission is applied.
  let bad : Wire.Submit := { site := 1, seq := 9, changes := #[
    { kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt [] 1 0 "lost") }) },
    { kind := some (.move { id := "intro", parent := "proof", rank := #[1] }) }] }
  room ← submitAs root room 30 bad ada.id
  check (match room.events.back?.bind (·.kind) with | some (.problem p) => p.seq == 9 | _ => false) "a cycle is refused"
  check ((room.rows.get? "proof").get!.text == "") "and nothing of it is applied"
  -- The composed notebook puts the child where its name is.
  room ← submitAs root room 40 { site := 1, seq := 10, changes := #[
    { kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt [] 1 0 "Easy.") }) }] } ada.id
  check (Room.compose room "intro" == #[.paragraph #[.text "First laim: ", .text "Easy.", .text " by induction"]])
    s!"composed: {Lean.toJson (Room.compose room "intro")}"
  -- Saving waits for a pause, then commits every changed row at once.
  check (!Room.due room 500 && Room.due room 1500) "saved after a pause"
  room ← Room.save room "editor"
  check room.dirty.isEmpty "saved"
  check (match room.events.back?.bind (·.kind) with | some (.saved _) => true | _ => false) "browsers hear it was saved"
  -- Opening the notebook again gives the same rows and text.
  let again ← Room.load root "ideas"
  check ((again.rows.get? "intro").map (·.text) == some live) "reloaded text"
  check ((again.rows.get? "proof").map (·.name) == some (some "proof")) "reloaded place"
  -- Sharing publicly needs every member. Ada and Bo edit, so both must agree.
  room ← submitAs root room 45 { site := 1, seq := 20, changes := #[{ kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt (room.rows.get! "proof").edits.toList 1 0 "Very ") }) }] } ada.id
  room ← submitAs root room 46 { site := 2, seq := 21, changes := #[{ kind := some (.text { row := "intro", edits := Wire.ofEdits (Text.typeAt (room.rows.get! "intro").edits.toList 2 0 "# ") }) }] } bo.id
  check (room.members.map (·.2) == #["ada", "bo"]) "the people who edited are members"
  -- Where a page may go: your own namespace, your groups', and the global one only for administrators.
  let (_, problem) ← shareAs root room ada.id (.propose "bo" "x" "")
  check problem.isSome "not in someone else's namespace"
  let (_, problem) ← shareAs root room ada.id (.propose "" "about" "")
  check problem.isSome "the global namespace is for administrators"
  let (r1, problem) ← shareAs root room ada.id (.propose "ada" "euler" "")
  room := r1
  check (problem.isNone && room.proposal.isSome) s!"proposed: {problem}"
  -- An edit before everyone agrees clears the approvals.
  room ← submitAs root room 47 { site := 1, seq := 22, changes := #[{ kind := some (.text { row := "proof", edits := Wire.ofEdits (Text.typeAt (room.rows.get! "proof").edits.toList 1 0 "!") }) }] } ada.id
  check ((room.proposal.map (·.approvals)) == some #[]) "an edit clears approvals"
  let (r2, _) ← shareAs root room bo.id .approve
  room := r2
  check (room.proposal.isSome) "one approval is not enough"
  check (← Room.publicPages root).isEmpty "nothing is public yet"
  let (r3, _) ← shareAs root room ada.id .approve
  room := r3
  check room.proposal.isNone "everyone agreed"
  check (((← Room.publicPages root).map (·.path)) == #["ada/euler.html"]) "published at /ada/euler"
  -- Two people who started from the same version both publish at one address. The second is refused,
  -- rather than leaving two pages at /ada/race. Ada does both, from two browsers.
  let start ← History.Version.current root
  let first : Page := ⟨"ada/race.html", "First", #[]⟩
  let second : Page := ⟨"ada/race.html", "Second", #[]⟩
  let asAda := fun (act : (σ : Type) → (c : Auth.Current σ) → Auth.Publish c (Room.spaceOf first.path) → IO (Except String String)) =>
    Auth.reading root fun σ c => do
      let some permission := c.publish? ada.id (Room.spaceOf first.path) | throw (IO.userError "Ada may publish at /ada")
      act σ c permission
  check ((← asAda fun _ _ p => Room.moveAddress root start first.path p "Publish" (some (Site.target first))).isOk) "the first publish"
  let late ← asAda fun _ _ p => Room.moveAddress root start first.path p "Publish" (some (Site.target second))
  check (match late with | .error e => e.startsWith "Someone else changed /ada/race" | .ok _ => false) s!"the second is refused: {late.toOption}"
  check (((← Room.publicPages root).filter (·.path == first.path)).map (·.title) == #["First"]) "one page at /ada/race"
  -- Publishing the same page again, or from the current version, is fine.
  check ((← asAda fun _ _ p => Room.moveAddress root start first.path p "Publish" (some (Site.target first))).isOk) "the same page again"
  check ((← asAda fun _ _ p => Room.publishPage (page := second) root p).isOk) "a later publish replaces it"
  check (((← Room.publicPages root).filter (·.path == first.path)).map (·.title) == #["Second"]) "replaced"
  -- Taking it down at the same moment as someone else replaces it is refused too.
  let start ← History.Version.current root
  check ((← asAda fun _ _ p => Room.publishPage root first p).isOk) "replaced again"
  check ((← asAda fun _ _ p => Room.moveAddress root start first.path p "Unpublish" none) matches .error _) "a stale take-down is refused"
  check ((← asAda fun _ _ p => Room.unpublishPage root first.path p).isOk) "a current take-down"
  check (!((← Room.publicPages root).any (·.path == first.path))) "taken down"
  -- Bo has no permission to publish at /ada at all.
  check (← Auth.reading root fun _ c => pure (c.publish? bo.id "ada").isNone) "Bo cannot publish at /ada"
  -- A group's members can publish into its namespace; others cannot.
  let .success _ boToken ← Auth.login root "bo" "a long enough password" | throw (IO.userError "login")
  let some boP ← Auth.authenticate root boToken | throw (IO.userError "auth")
  check ((← Auth.createGroup root boP "club").isOk) "a group is created"
  check ((← Auth.createGroup root boP "ada").isOk == false) "groups and users share names"
  let (_, problem) ← shareAs root room ada.id (.propose "club" "notes" "")
  check problem.isSome "Ada is not in the club yet"
  let .success _ adaToken ← Auth.login root "ada" "a long enough password" | throw (IO.userError "login")
  let some adaP ← Auth.authenticate root adaToken | throw (IO.userError "auth")
  check ((← Auth.propose root boP "club" #[(true, "ada")]) matches .ok false) "Bo proposes adding Ada"
  check ((← Auth.groups root).any fun g => g.name == "club" && !g.members.contains ada.id) "not until Ada agrees"
  let some (asked, _, _) := (← Auth.openProposals root).find? (·.1.group == "club") | throw (IO.userError "open")
  check ((← Auth.approve root adaP asked.id) matches .ok (some _)) "Ada agrees, and joins"
  let (r4, problem) ← shareAs root room ada.id (.propose "club" "notes" "intro")
  check problem.isNone s!"Ada can now publish to /club: {problem}"
  -- An administrator can publish to the site's own addresses, but not over a user's or group's namespace.
  let admin ← Auth.addUser root "root-admin" .admin "a long enough password"
  let (_, problem) ← shareAs root room admin.id (.propose "" "ada" "")
  check problem.isSome "a global page cannot take a user's name"
  let (_, problem) ← shareAs root room admin.id (.propose "" "about" "")
  check problem.isNone s!"an administrator publishes /about: {problem}"
  check (room.published == #["ada/euler.html"]) "the notebook remembers what it published"
  -- The site's front page is the global page `index`, for administrators only.
  let (_, problem) ← shareAs root room admin.id (.propose "" "index" "")
  check problem.isNone s!"an administrator can propose the front page: {problem}"
  let (_, problem) ← shareAs root room ada.id (.propose "" "index" "")
  check problem.isSome "only administrators set the front page"
  -- A decline ends a proposal.
  let (r5, _) ← shareAs root r4 bo.id .decline
  room := r5
  check room.proposal.isNone "declined"
  -- Taking a page down needs no agreement: Bo edited the notebook, so Bo can take /ada/euler down.
  let stranger ← Auth.addUser root "cy" .editor "a long enough password"
  let (_, problem) ← shareAs root room stranger.id (.unpublish "ada/euler")
  check problem.isSome "someone who neither edited it nor owns /ada cannot take it down"
  let (r6, problem) ← shareAs root room bo.id (.unpublish "ada/euler")
  room := r6
  check (problem.isNone && room.published.isEmpty) s!"Bo took it down: {problem}"
  let gone ← Room.publicPages root
  check (!(gone.any (·.path == "ada/euler.html"))) "no longer on the site"
  -- A notebook in a group's namespace: only members open it, and someone who leaves stops blocking a share.
  check (Room.validNotebook "club/plans" && !Room.validNotebook "a/b/c" && !Room.validNotebook "Club/plans") "notebook names"
  check (← Auth.canOpen root ada.id "club/plans") "Ada is in the club"
  check (!(← Auth.canOpen root stranger.id "club/plans")) "Cy is not"
  check (← Auth.canOpen root stranger.id "ideas") "everyone opens the site's notebooks"
  check (← Auth.canOpen root admin.id "club/plans") "administrators open every notebook"
  let mut club ← Room.load root "club/plans"
  club ← submitAs root club 60 { site := 1, seq := 1, changes := #[{ kind := some (.add { id := "a", parent := "", rank := #[1] }) }] } ada.id
  club ← submitAs root club 61 { site := 2, seq := 1, changes := #[{ kind := some (.text { row := "a", edits := Wire.ofEdits (Text.typeAt [] 2 0 "Plans") }) }] } bo.id
  let (c1, problem) ← shareAs root club bo.id (.propose "club" "plans" "")
  club := c1
  check (problem.isNone && club.proposal.isSome) s!"Bo proposes: {problem}"
  check ((← Auth.leave root adaP "club").isOk) "Ada leaves the club"
  let (c2, problem) ← shareAs root club bo.id .approve
  club := c2
  check problem.isNone s!"approve: {problem}"
  check (club.members.map (·.2) == #["bo"] && club.proposal.isNone) "Ada no longer blocks the share, so it is published"
  check ((← Room.publicPages root).any (·.path == "club/plans.html")) "/club/plans is public"
  club ← Room.save club "editor"
  check ((← Room.load root "club/plans").rows.contains "a") "a group notebook is saved in its own scope"
  -- Including a post from GitHub: the address, front matter, links, and the copy the notebook keeps.
  check (Include.rawUrl "https://github.com/ada/blog/blob/main/posts/hi.md" == "https://raw.githubusercontent.com/ada/blog/main/posts/hi.md") "raw address"
  check (Include.hostOf "https://user@evil.example/x" == none && Include.hostOf "http://raw.githubusercontent.com/x" == none) "only plain https hosts"
  check (Include.frontMatter "---\ntitle: \"Hello, world\"\ndate: 2026-01-01\n---\nBody\n" == ("Hello, world", "Body\n")) "front matter"
  let raw := "https://raw.githubusercontent.com/ada/blog/main/posts/hi.md"
  let .ok src := Include.read raw "---\ntitle: Hi\n---\nSee [next](next.md), $e^{i\\pi}$ and ![a](img/a.png).\n" 0 "u"
    | throw (IO.userError "read")
  let ok := match src.blocks with
    | #[.heading 1 #[.text "Hi"], .paragraph xs] =>
      xs.any (fun | .link "https://github.com/ada/blog/blob/main/posts/next.md" _ _ => true | _ => false) &&
      xs.any (fun | .image "https://raw.githubusercontent.com/ada/blog/main/posts/img/a.png" _ _ => true | _ => false) &&
      xs.any (fun | .math .. => true | _ => false)
    | _ => false
  check ok s!"the post's blocks: {repr (src.blocks.map PuddingDB.encode)}"
  let mut post ← Room.load root "post"
  post ← submitAs root post 70 { site := 1, seq := 1, changes := #[{ kind := some (.add { id := "p", parent := "", rank := #[1] }) }] } ada.id
  post ← submitAs root post 71 { site := 1, seq := 2, changes := #[{ kind := some (.text { row := "p", edits := Wire.ofEdits (Text.typeAt [] 1 0 "```include\nhttps://example.org/hi.md\n```\n") }) }] } ada.id
  check (post.missing == #["https://example.org/hi.md"]) s!"the include is waiting to be fetched: {post.missing}"
  let (p1, _) ← shareAs root post ada.id (.propose "ada" "hi" "")
  check (p1.proposal.isSome && (← Room.publicPages root).all (·.path != "ada/hi.html")) "not shared before the file is fetched"
  post := Room.fetched post "https://example.org/hi.md" (.ok { src with url := "https://example.org/hi.md" })
  check (post.missing.isEmpty && (Room.compose post "p").size == 2) "composing puts the copy in place"
  let (p2, problem) ← shareAs root post ada.id (.propose "ada" "hi" "")
  post := p2
  check (problem.isNone && (← Room.publicPages root).any (fun pg => pg.path == "ada/hi.html" && pg.title == "Hi")) s!"shared with the post's title: {problem}"
  post ← Room.save post "editor"
  check ((← Room.load root "post").sources.contains "https://example.org/hi.md") "the copy is saved with the notebook"
  -- Removing a row removes the rows below it.
  room ← submitAs root room 50 { site := 1, seq := 11, changes := #[{ kind := some (.remove "intro") }] } ada.id
  check room.rows.isEmpty "removed with its children"
  room ← Room.save room "editor"
  check (← Room.load root "ideas").rows.isEmpty "removed in the database too"
  check (← Room.load root "ideas").published.isEmpty "what the notebook published is saved"
  accountTests root ada.id boToken
  groupTests root
  placeTests root
  IO.println "room tests passed"
