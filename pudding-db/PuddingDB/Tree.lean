import PuddingDB.Model
import PuddingDB.NameKey
import Std.Data.HashSet
import Std.Data.String.ToNat

/-! Hash trees made of ordinary triples. A tree's shape depends only on its contents, so equal contents
have one hash, however they were reached. An update adds nodes only along the paths that change.

A leaf holds up to 16 triples, and a branch has up to 16 children, chosen by one 4-bit digit of the key.
In a set, the key is the member's hash. In a pointer map, it is the pointer's name itself, its bytes from
the top, so a pointer map is in name order and the pointers that share a prefix share a subtree. Either
way the key depends only on the entry, so the shape still depends only on the contents.

A branch splits on the highest digit at which its keys differ, and records which digit that is. A digit
that all of its keys share gets no node, so names with a long common prefix, such as `row/`, do not make a
chain of branches with one child each, which every update would otherwise rewrite.

The database runs this code, and the theorems at the end are about this same code. -/

namespace PuddingDB.Tree
open Merkle Log

def maxLeaf := 16

/-- The longest pointer name, in bytes. -/
def maxName := 256

/-- Keys have `4 * levels` bits, and each level uses 4 of them: enough for the longest name. -/
def levels := 2 * maxName

/-- A pointer name can be a key: at most `maxName` bytes of UTF-8, and without the zero byte, which pads
shorter names. -/
def validName (name : String) : Bool :=
  name.toUTF8.toList.length ≤ maxName && name.toUTF8.toList.all (· != 0)

/-- A member's key: its hash, in the top bits. -/
def hashKey (h : Hash) : Hash := h <<< (4 * (levels - 64))

/-- A pointer's key: its name's bytes, the first in the top bits. Shorter names are padded with zero bytes,
so keys are in the same order as names, and the keys of names with a common prefix share their top
digits (`NameKey.prefixed_key`). -/
def nameKey (name : String) : Hash := NameKey.key levels name

def memberAtom : Atom := ⟨.member, ""⟩
def memberHash : Hash := atomHash memberAtom

/-- The key of an entry whose edge is this atom and whose child has this hash. -/
def keyOf (edge : Atom) (child : Hash) : Hash :=
  if edge.kind = .member then hashKey child else nameKey edge.text

structure Entry where
  edge : Stored
  child : Stored
  /-- Where the entry goes in the tree. `Entry.Ok` checks that it is `keyOf` the edge's atom. -/
  key : Hash
  deriving Inhabited

def Entry.pair (e : Entry) : Pair := (e.edge.hash, e.child.hash)
/-- What the tree's hash depends on: each entry's key and triple. -/
def Entry.keyed (e : Entry) : Hash × Pair := (e.key, e.pair)


/-- Digit `below` of a key, counted from the bottom: which child the key belongs to, in a branch that
splits on that digit. -/
def digit (below : Nat) (key : Hash) : Nat := (key >>> (4 * below)) % 16

/-- The edge from a branch to a child: the digit the branch splits on, and the child's value of it. -/
def branchAtom (pivot d : Nat) : Atom := ⟨.branch, toString (16 * pivot + d)⟩

theorem digit_eq (below key : Nat) : digit below key = NameKey.digit below key := by
  simp only [digit, NameKey.digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Whether these keys all have the same digit `below`. A tree has no node for such a digit. -/
def same (below : Nat) : List Hash → Bool
  | [] => true
  | k :: ks => ks.all fun k' => digit below k' == digit below k

/-- Whether two keys have the same digits from `lo` up to, but not including, `hi`. -/
def agrees (lo hi : Nat) (a b : Hash) : Bool :=
  (List.range' lo (hi - lo)).all fun j => digit j a == digit j b

/-- The hash that a tree with these contents must have. It depends only on the contents. -/
def rootHash : Nat → List (Hash × Pair) → Option Hash
  | levels, pairs =>
    if pairs.isEmpty then none
    else if pairs.length ≤ maxLeaf then some (nodeHash (pairs.map Prod.snd))
    else match levels with
      | 0 => none
      | below + 1 =>
        if same below (pairs.map Prod.fst) then rootHash below pairs
        else some <| nodeHash <| (List.range 16).filterMap fun d =>
          (rootHash below (pairs.filter fun p => digit below p.1 = d)).map (atomHash (branchAtom below d), ·)

/-- Split items into 16 lists in one pass. -/
def buckets (f : α → Nat) (xs : List α) : Array (List α) :=
  xs.foldr (fun x groups => groups.modify (f x) (x :: ·)) (Array.replicate 16 [])

theorem buckets_get (f : α → Nat) (xs : List α) {d : Nat} (h : d < 16) :
    (buckets f xs)[d]?.getD [] = xs.filter fun x => f x = d := by
  have size : ∀ xs : List α, (buckets f xs).size = 16 := by
    intro xs
    induction xs with
    | nil => simp [buckets]
    | cons x xs ih => simpa [buckets] using ih
  induction xs with
  | nil => simp [buckets, h]
  | cons x xs ih =>
    have step : buckets f (x :: xs) = (buckets f xs).modify (f x) (x :: ·) := rfl
    have here : d < (buckets f xs).size := by rw [size]; exact h
    rw [step, Array.getElem?_modify]
    rw [Array.getElem?_eq_getElem here, Option.getD_some] at ih
    rw [Array.getElem?_eq_getElem here, List.filter_cons, ← ih]
    by_cases eq : f x = d <;> simp [eq]

/-- The children of a branch, by digit. -/
abbrev Children := List (Nat × Stored)

def Children.get? (children : Children) (d : Nat) : Option Stored :=
  (children.find? (·.1 == d)).map Prod.snd

inductive Level where
  | leaf (entries : List Entry)
  /-- A branch splits on digit `pivot`. The digits above it are the same in all of its keys. -/
  | branch (pivot : Nat) (children : Children)

section
variable {m : Type → Type} [Monad m]

@[specialize] def readChild (store : Store m) (edge : Edge) : m (Nat × Stored) := do
  let some ⟨.branch, text⟩ ← store.atom? edge.1 | store.fail "damaged database: invalid branch"
  let some n := text.toNat? | store.fail "damaged database: invalid branch"
  return (n, ← store.stored edge.2)

@[specialize] def readEntry (store : Store m) (edge : Edge) : m Entry := do
  let some a ← store.atom? edge.1 | store.fail "damaged database: invalid tree entry"
  let e ← store.stored edge.1
  let c ← store.stored edge.2
  return ⟨e, c, keyOf a c.hash⟩

@[specialize] def readLevel (store : Store m) (root : Stored) : m Level := do
  let .at offset := root.link | store.fail "damaged database: expected a tree node"
  let edges ← store.node offset
  let some first := edges.head? | store.fail "damaged database: an empty tree node"
  match ← store.atom? first.1 with
  | some ⟨.branch, _⟩ =>
    match ← edges.mapM (readChild store) with
    | [] => store.fail "damaged database: an empty tree node"
    | c :: cs =>
      if (c :: cs).all (·.1 / 16 == c.1 / 16) then
        return .branch (c.1 / 16) ((c :: cs).map fun c => (c.1 % 16, c.2))
      else store.fail "damaged database: a branch splits on two digits"
  | _ => return .leaf (← edges.mapM (readEntry store))

/-- Make each child, and leave out the empty ones. -/
@[specialize] def makeChildren (make : Nat → m (Option Stored)) : List Nat → m Children
  | [] => return []
  | d :: ds => do
    let child ← make d
    let rest ← makeChildren make ds
    match child with
    | none => return rest
    | some child => return (d, child) :: rest

@[specialize] def putBranch (store : Store m) (pivot : Nat) (children : Children) (older : Option Nat) :
    m (Option Stored) := do
  let edges ← children.mapM fun (d, child) => return (← store.putAtom (branchAtom pivot d), child)
  return some (← store.putNode edges older)

/-- Build a tree from nothing. -/
@[specialize] def build (store : Store m) (entries : List Entry) (older : Option Nat := none) (level : Nat := levels) : m (Option Stored) := do
    if entries.isEmpty then return none
    if entries.length ≤ maxLeaf then
      return some (← store.putNode (entries.map fun e => (e.edge, e.child)) older)
    match _h : level with
    | 0 => store.fail "two different keys have the same hash"
    | below + 1 =>
      if same below (entries.map Entry.key) then build store entries older below
      else
        let groups := buckets (fun e => digit below e.key) entries
        putBranch store below (← makeChildren (fun d => build store (groups[d]?.getD []) none below) (List.range 16)) older
termination_by level

/-- Add the entries of each child in turn. With a limit, stop once it is passed. -/
@[specialize] def gather (read : Stored → m (List Entry)) (limit : Option Nat) : Children → List Entry → m (List Entry)
  | [], found => return found
  | (_, child) :: rest, found => do
    if limit.any (· < found.length) then return found
    gather read limit rest ((← read child) ++ found)

/-- Every entry, in no particular order. With a limit, this can stop early once it is passed. -/
@[specialize] def entries (store : Store m) (root : Option Stored) (limit : Option Nat := none) (level : Nat := levels) : m (List Entry) := do
    let some root := root | return []
    match ← readLevel store root with
    | .leaf found => return found
    | .branch pivot children =>
      if _h : pivot < level then gather (fun child => entries store (some child) limit pivot) limit children []
      else store.fail "damaged database: a tree is too deep"
termination_by level

@[specialize] def find? (store : Store m) (root : Option Stored) (key : Hash) (level : Nat := levels) : m (Option Entry) := do
    let some root := root | return none
    match ← readLevel store root with
    | .leaf found => return found.find? (·.key == key)
    | .branch pivot children =>
      if _h : pivot < level then find? store (children.get? (digit pivot key)) key pivot
      else store.fail "damaged database: a tree is too deep"
termination_by level

/-- The key of some entry. Every key in a tree has the same digits above its root's pivot, so this tells
what they are. -/
@[specialize] def anyKey (store : Store m) (root : Stored) (level : Nat) : m Hash := do
    match ← readLevel store root with
    | .leaf (e :: _) => return e.key
    | .branch pivot ((_, child) :: _) =>
      if _h : pivot < level then anyKey store child pivot
      else store.fail "damaged database: a tree is too deep"
    | _ => store.fail "damaged database: an empty tree node"
termination_by level

/-- Whether a key's top digits, from a tree with this many levels, are these. -/
def prefixed : Nat → List Nat → Hash → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | below + 1, d :: ds, key => digit below key == d && prefixed below ds key

theorem prefixed_eq : ∀ (level : Nat) (ds : List Nat) (key : Hash), prefixed level ds key = NameKey.prefixed level ds key
  | _, [], _ => by simp [prefixed, NameKey.prefixed]
  | 0, _ :: _, _ => by simp [prefixed, NameKey.prefixed]
  | below + 1, d :: ds, key => by simp [prefixed, NameKey.prefixed, digit_eq, prefixed_eq below ds key]

/-- Whether the top digits of a tree's keys, which they all share, are these. -/
@[specialize] def sharedMatch (store : Store m) (root : Stored) (level : Nat) (digits : List Nat) : m Bool :=
  if digits.isEmpty then pure true
  else anyKey store root level >>= fun k => pure (prefixed level digits k)

/-- The entries whose keys start with these digits. Only the subtree that holds them is read. -/
@[specialize] def under (store : Store m) (root : Option Stored) (digits : List Nat) (level : Nat := levels) :
    m (List Entry) := do
  match digits with
  | [] => entries store root none level
  | d :: ds =>
    let some r := root | return []
    match ← readLevel store r with
    | .leaf found => return found.filter fun e => prefixed level (d :: ds) e.key
    | .branch pivot children =>
      if _h : pivot < level then
        -- The digits above the pivot are the same in every key here, so one key says if they match.
        let skip := level - 1 - pivot
        let shared ← sharedMatch store r level ((d :: ds).take skip)
        if !shared then return []
        else match (d :: ds).drop skip with
          | [] => entries store root none level
          | d' :: ds' => under store (children.get? d') ds' pivot
      else store.fail "damaged database: a tree is too deep"
termination_by level

/-- What a tree should hold after an update. An added entry replaces any with the same key. -/
def edited (remove : List Hash) (add old : List Entry) : List Entry :=
  let gone := Std.HashSet.ofList (remove ++ add.map Entry.key)
  old.filter (!gone.contains ·.key) ++ add

/-- Update each child of a branch on digit `below`, with `child`, and make the node for what they then
hold: a leaf if few enough entries are left, as `build` would make, the only child if just one is left,
and otherwise a branch. -/
@[specialize] def spread (store : Store m) (child : Option Stored → List Hash → List Entry → m (Option Stored))
    (below : Nat) (children : Children) (remove : List Hash) (add : List Entry) (older : Option Nat) :
    m (Option Stored) := do
  let removes := buckets (digit below) remove
  let adds := buckets (fun e => digit below e.key) add
  let next ← makeChildren (fun d =>
    child (children.get? d) (removes[d]?.getD []) (adds[d]?.getD [])) (List.range 16)
  let rest ← gather (fun c => entries store (some c) (some maxLeaf) below) (some maxLeaf) next []
  if rest.length ≤ maxLeaf then build store rest older (below + 1)
  else match next with
    | [(_, c)] => return some c
    | _ => putBranch store below next older

/-- Remove keys, then add entries. Changed nodes can fall back to the node they replace. -/
@[specialize] def update (store : Store m) (root : Option Stored) (remove : List Hash) (add : List Entry) (level : Nat := levels) : m (Option Stored) := do
    if remove.isEmpty && add.isEmpty then return root
    let some old := root | build store add none level
    let older := match old.link with
      | .at offset => some offset
      | .atom _ => none
    match ← readLevel store old, _h : level with
    | .leaf found, _ => build store (edited remove add found) older level
    | .branch _ _, 0 => store.fail "damaged database: a tree is too deep"
    | .branch pivot children, below + 1 =>
      if pivot = below then
        spread store (fun c remove add => update store c remove add below) below children remove add older
      else if _p : pivot < below then do
        -- Every key here has the same digits above the pivot. If the added keys have them too, the
        -- update is below them. Otherwise this node becomes the one child of a branch on this digit.
        let k ← anyKey store old (below + 1)
        if add.all (fun e => agrees (pivot + 1) (below + 1) e.key k) then update store root remove add (pivot + 1)
        else
          spread store (fun c remove add => update store c remove add below) below [(digit below k, old)]
            remove add older
      else store.fail "damaged database: a tree is too deep"
termination_by level

end

/-! ### What a stored tree means -/

open Model

/-- An entry that can be stored in a tree. Its edge cannot be mistaken for a branch. -/
def Entry.Ok (s : Model) (e : Entry) : Prop :=
  s.Valid e.edge ∧ s.Valid e.child ∧ ∃ a, s.atomAt? e.edge.link = some a ∧ a.kind ≠ .branch ∧
    e.key = keyOf a e.child.hash

/-- Each digit is used at most once, in order. -/
def Children.Over (ds : List Nat) (children : Children) : Prop :=
  children = ds.filterMap fun d => (children.get? d).map (d, ·)

/-- A triple of a branch on digit `pivot`: its edge, its digit and its child. -/
structure Children.Part (s : Model) (pivot : Nat) (p : Stored × Nat × Stored) : Prop where
  edge : s.Valid p.1
  hash : p.1.hash = atomHash (branchAtom pivot p.2.1)
  atom : s.atomAt? p.1.link = some (branchAtom pivot p.2.1)
  child : s.Valid p.2.2

/-- The stored root is the one correct tree for these entries. A digit that all of the keys share has no
node: the tree is the one for the digits below it. -/
def Holds (s : Model) (level : Nat) (root : Option Stored) (xs : List Entry) : Prop :=
  match root with
  | none => xs = []
  | some root => xs ≠ [] ∧ s.Valid root ∧ (∀ e ∈ xs, e.Ok s) ∧
    ∃ i h links, root.link = .at i ∧ s.objects i = some (.node h links) ∧
      if xs.length ≤ maxLeaf then links.Perm (xs.map fun e => (e.edge.link, e.child.link))
      else match level with
        | 0 => False
        | below + 1 =>
          if same below (xs.map Entry.key) then Holds s below (some root) xs
          else ∃ parts : List (Stored × Nat × Stored),
            links.Perm (parts.map fun p => (p.1.link, p.2.2.link)) ∧ (∀ p ∈ parts, Children.Part s below p) ∧
            Children.Over (List.range 16) (parts.map Prod.snd) ∧
            ∀ d < 16, Holds s below (Children.get? (parts.map Prod.snd) d) (xs.filter fun e => digit below e.key = d)

/-! ### Shared digits -/

/-- Two keys have the same digits from `lo` up to, but not including, `hi`. -/
def Agree (lo hi : Nat) (a b : Hash) : Prop := ∀ j, lo ≤ j → j < hi → digit j a = digit j b

theorem agrees_iff {lo hi : Nat} {a b : Hash} : agrees lo hi a b = true ↔ Agree lo hi a b := by
  simp only [agrees, List.all_eq_true, List.mem_range', beq_iff_eq, Agree]
  constructor
  · intro h j lo_le lt
    exact h j ⟨j - lo, by omega, by omega⟩
  · rintro h _ ⟨i, lt, rfl⟩
    exact h _ (by omega) (by omega)

theorem Agree.mono {lo hi lo' hi' : Nat} {a b : Hash} (h : Agree lo hi a b) (l : lo ≤ lo') (r : hi' ≤ hi) :
    Agree lo' hi' a b := fun j hl hr => h j (by omega) (by omega)

theorem same_iff {below : Nat} {ks : List Hash} :
    same below ks = true ↔ ∀ a ∈ ks, ∀ b ∈ ks, digit below a = digit below b := by
  cases ks with
  | nil => simp [same]
  | cons k ks =>
    simp only [same, List.all_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h a ha b hb
      have da : digit below a = digit below k := by
        rcases ha with rfl | ha
        · rfl
        · exact h a ha
      have db : digit below b = digit below k := by
        rcases hb with rfl | hb
        · rfl
        · exact h b hb
      rw [da, db]
    · intro h a ha
      exact h a (.inr ha) k (.inl rfl)

theorem same_perm {below : Nat} {ks ls : List Hash} (p : ks.Perm ls) : same below ks = same below ls := by
  rw [Bool.eq_iff_iff, same_iff, same_iff]
  simp only [p.mem_iff]

theorem same_of_digit {below d : Nat} {xs : List Entry} (h : ∀ e ∈ xs, digit below e.key = d) :
    same below (xs.map Entry.key) = true := by
  rw [same_iff]
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  rw [h x hx, h y hy]

theorem map_keyed_fst (xs : List Entry) : (xs.map Entry.keyed).map Prod.fst = xs.map Entry.key := by
  rw [List.map_map]; rfl

/-! ### Trees -/

theorem Entry.Ok.mono {s t : Model} (le : s.Le t) {e : Entry} (h : e.Ok s) : e.Ok t := by
  obtain ⟨edge, child, a, atom, kind, key⟩ := h
  exact ⟨le.valid edge, le.valid child, a, le.atomAt? atom, kind, key⟩

theorem Holds.mono {s t : Model} (le : s.Le t) {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) : Holds t level root xs := by
  induction level generalizing root xs with
  | zero =>
    cases root with
    | none => exact h
    | some root =>
      unfold Holds at h ⊢
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      refine ⟨ne, le.valid valid, fun e he => (ok e he).mono le, i, hash, links, link, le _ _ found, rest⟩
  | succ below ih =>
    cases root with
    | none => exact h
    | some root =>
      unfold Holds at h ⊢
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      refine ⟨ne, le.valid valid, fun e he => (ok e he).mono le, i, hash, links, link, le _ _ found, ?_⟩
      split
      · rename_i small
        rwa [ite_eq_left small] at rest
      · rename_i large
        rw [ite_eq_right large] at rest
        dsimp only at rest ⊢
        split
        · rename_i shared
          rw [ite_eq_left shared] at rest
          exact ih rest
        · rename_i shared
          rw [ite_eq_right shared] at rest
          obtain ⟨parts, perm, good, over, children⟩ := rest
          exact ⟨parts, perm, fun p hp => ⟨le.valid (good p hp).edge, (good p hp).hash,
            le.atomAt? (good p hp).atom, le.valid (good p hp).child⟩, over, fun d hd => ih (children d hd)⟩

/-- A tree's entries have no order. -/
theorem Holds.perm {s : Model} {level : Nat} {root : Option Stored} {xs ys : List Entry}
    (h : Holds s level root xs) (p : xs.Perm ys) : Holds s level root ys := by
  induction level generalizing root xs ys with
  | zero =>
    cases root with
    | none => unfold Holds at h ⊢; subst h; exact List.perm_nil.mp p.symm
    | some root =>
      unfold Holds at h ⊢
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      refine ⟨fun e => ne (List.perm_nil.mp (e ▸ p)), valid, fun e he => ok e (p.mem_iff.mpr he),
        i, hash, links, link, found, ?_⟩
      rw [← p.length_eq]
      split
      · rename_i small
        rw [ite_eq_left small] at rest
        exact rest.trans (p.map _)
      · rename_i large
        rwa [ite_eq_right large] at rest
  | succ below ih =>
    cases root with
    | none => unfold Holds at h ⊢; subst h; exact List.perm_nil.mp p.symm
    | some root =>
      unfold Holds at h ⊢
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      refine ⟨fun e => ne (List.perm_nil.mp (e ▸ p)), valid, fun e he => ok e (p.mem_iff.mpr he),
        i, hash, links, link, found, ?_⟩
      rw [← p.length_eq]
      split
      · rename_i small
        rw [ite_eq_left small] at rest
        exact rest.trans (p.map _)
      · rename_i large
        rw [ite_eq_right large] at rest
        dsimp only at rest ⊢
        rw [same_perm (p.map Entry.key)] at rest
        split
        · rename_i shared
          rw [ite_eq_left shared] at rest
          exact ih rest p
        · rename_i shared
          rw [ite_eq_right shared] at rest
          obtain ⟨parts, perm, good, over, children⟩ := rest
          exact ⟨parts, perm, good, over, fun d hd => ih (children d hd) (p.filter _)⟩

theorem Holds.ne {s : Model} {level : Nat} {root : Stored} {xs : List Entry}
    (h : Holds s level (some root) xs) : xs ≠ [] := by
  unfold Holds at h
  exact h.1

/-- A digit that all of the keys share makes no difference to the tree. -/
theorem Holds.succ_iff {s : Model} {below : Nat} {root : Option Stored} {xs : List Entry}
    (shared : same below (xs.map Entry.key) = true) :
    Holds s (below + 1) root xs ↔ Holds s below root xs := by
  cases root with
  | none => unfold Holds; exact Iff.rfl
  | some root =>
    constructor
    · intro h
      unfold Holds at h
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      split at rest
      · rename_i small
        unfold Holds
        exact ⟨ne, valid, ok, i, hash, links, link, found, by rw [ite_eq_left small]; exact rest⟩
      · dsimp only at rest
        rwa [ite_eq_left shared] at rest
    · intro h
      have h' := h
      unfold Holds at h'
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h'
      unfold Holds
      refine ⟨ne, valid, ok, i, hash, links, link, found, ?_⟩
      split
      · rename_i small
        rwa [ite_eq_left small] at rest
      · dsimp only
        rw [ite_eq_left shared]
        exact h

/-- Digits that all of the keys share make no difference to the tree. -/
theorem Holds.lift {s : Model} {lo hi : Nat} {root : Option Stored} {xs : List Entry} {k : Hash}
    (agree : ∀ e ∈ xs, Agree lo hi e.key k) (le : lo ≤ hi) :
    Holds s hi root xs ↔ Holds s lo root xs := by
  obtain ⟨n, rfl⟩ : ∃ n, hi = lo + n := ⟨hi - lo, by omega⟩
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Holds.succ_iff
      (same_of_digit (d := digit (lo + n) k) fun e he => agree e he (lo + n) (by omega) (by omega))]
    exact ih (fun e he => (agree e he).mono (Nat.le_refl _) (by omega)) (by omega)
theorem Holds.valid {s : Model} {level : Nat} {root : Stored} {xs : List Entry}
    (h : Holds s level (some root) xs) : s.Valid root := by
  unfold Holds at h
  exact h.2.1

theorem Holds.ok {s : Model} {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) : ∀ e ∈ xs, e.Ok s := by
  unfold Holds at h
  split at h
  · simp [h]
  · exact h.2.2.1

theorem filterMap_congr' {f g : α → Option β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]


/-- The order of a tree's contents cannot affect its hash. -/
theorem rootHash_perm {level : Nat} {ps qs : List (Hash × Pair)} (h : ps.Perm qs) :
    rootHash level ps = rootHash level qs := by
  induction level generalizing ps qs with
  | zero =>
    unfold rootHash
    simp only [nodeHash_perm (h.map Prod.snd), h.length_eq, List.isEmpty_iff_length_eq_zero]
  | succ below ih =>
    unfold rootHash
    simp only [nodeHash_perm (h.map Prod.snd), h.length_eq, List.isEmpty_iff_length_eq_zero,
      same_perm (h.map Prod.fst), ih h, fun d => ih (h.filter fun p => decide (digit below p.1 = d))]

/-- Equal contents have one root hash, in any database and after any changes. -/
theorem Holds.hash {s : Model} (good : s.Good) {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) : root.map Stored.hash = rootHash level (xs.map Entry.keyed) := by
  induction level generalizing root xs with
  | zero =>
    cases root with
    | none => unfold Holds at h; subst h; rfl
    | some root =>
      unfold Holds at h
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
      split at rest
      · rename_i small
        unfold rootHash
        simp only [List.isEmpty_map, List.isEmpty_iff, ne, ↓reduceIte, List.length_map, small, Option.map_some]
        rw [hash_of_links good (parts := xs.map fun e => (e.edge, e.child)) valid link found]
        · simp only [List.map_map]; rfl
        · intro p hp
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          exact ⟨(ok e he).1, (ok e he).2.1⟩
        · rw [List.map_map]; exact rest
      · exact rest.elim
  | succ below ih =>
    cases root with
    | none => unfold Holds at h; subst h; rfl
    | some root =>
      have h' := h
      unfold Holds at h'
      obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h'
      split at rest
      · rename_i small
        unfold rootHash
        simp only [List.isEmpty_map, List.isEmpty_iff, ne, ↓reduceIte, List.length_map, small, Option.map_some]
        rw [hash_of_links good (parts := xs.map fun e => (e.edge, e.child)) valid link found]
        · simp only [List.map_map]; rfl
        · intro p hp
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          exact ⟨(ok e he).1, (ok e he).2.1⟩
        · rw [List.map_map]; exact rest
      · rename_i large
        dsimp only at rest
        split at rest
        · rename_i shared
          rw [ih rest]
          conv => rhs; unfold rootHash
          simp only [List.isEmpty_map, List.isEmpty_iff, ne, ↓reduceIte, List.length_map, large,
            map_keyed_fst, shared]
        · rename_i shared
          obtain ⟨parts, perm, goodParts, over, children⟩ := rest
          unfold rootHash
          simp only [List.isEmpty_map, List.isEmpty_iff, ne, ↓reduceIte, List.length_map, large, Option.map_some,
            map_keyed_fst, shared]
          rw [hash_of_links good (parts := parts.map fun p => (p.1, p.2.2)) valid link found]
          · congr 2
            have : (parts.map fun p => (p.1, p.2.2)).map (fun p => (p.1.hash, p.2.hash)) =
                (parts.map Prod.snd).map fun c => (atomHash (branchAtom below c.1), c.2.hash) := by
              simp only [List.map_map]
              exact List.map_congr_left fun p hp => by simp [(goodParts p hp).hash]
            rw [this, over, List.map_filterMap]
            apply filterMap_congr'
            intro d hd
            have := ih (children d (List.mem_range.mp hd))
            rw [List.filter_map]
            change _ = Option.map _ (rootHash below ((xs.filter fun e => decide (digit below e.key = d)).map Entry.keyed))
            rw [← this]
            cases Children.get? (parts.map Prod.snd) d <;> rfl
          · intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact ⟨(goodParts q hq).edge, (goodParts q hq).child⟩
          · rw [List.map_map]; exact perm
namespace Children

theorem get?_cons (d : Nat) (child : Stored) (rest : Children) (k : Nat) :
    get? ((d, child) :: rest) k = if d = k then some child else get? rest k := by
  by_cases h : d = k <;> simp [get?, h]

theorem get?_none {children : Children} {d : Nat} (h : ∀ c ∈ children, c.1 ≠ d) : children.get? d = none := by
  simp only [get?, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  exact h

theorem Over.mem {ds : List Nat} {children : Children} (h : Over ds children) {c : Nat × Stored}
    (hc : c ∈ children) : c.1 ∈ ds ∧ children.get? c.1 = some c.2 := by
  rw [h] at hc
  obtain ⟨d, hd, eq⟩ := List.mem_filterMap.mp hc
  obtain ⟨child, get, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨hd, get⟩

/-- The digits are a sublist of the allowed ones. -/
theorem Over.nodup {ds : List Nat} {children : Children} (h : Over ds children) (nodup : ds.Nodup) :
    (children.map Prod.fst).Nodup := by
  have sub : ∀ (get : Nat → Option Stored) (ds : List Nat),
      ((ds.filterMap fun d => (get d).map (d, ·)).map Prod.fst).Sublist ds := by
    intro get ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      cases hd : get d with
      | none => simpa [List.filterMap_cons, hd] using ih.cons d
      | some c => simpa [List.filterMap_cons, hd] using ih.cons_cons d
  rw [h]
  exact (sub _ _).nodup nodup

theorem get?_iff {children : Children} (nodup : (children.map Prod.fst).Nodup) {d : Nat} {child : Stored} :
    children.get? d = some child ↔ (d, child) ∈ children := by
  induction children with
  | nil => simp [get?]
  | cons c rest ih =>
    obtain ⟨k, x⟩ := c
    simp only [List.map_cons, List.nodup_cons] at nodup
    rw [get?_cons]
    split
    · rename_i eq
      subst eq
      simp only [Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · exact fun h => .inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem h) nodup.1
    · rename_i ne
      rw [ih nodup.2]
      simp [Ne.symm ne]

theorem get?_perm {a b : Children} (nodup : (a.map Prod.fst).Nodup) (perm : b.Perm a) (d : Nat) :
    b.get? d = a.get? d := by
  have nodup' : (b.map Prod.fst).Nodup := (perm.map Prod.fst).nodup_iff.mpr nodup
  apply Option.ext
  intro child
  rw [get?_iff nodup, get?_iff nodup', perm.mem_iff]

end Children

theorem digit_lt (below : Nat) (key : Hash) : digit below key < 16 := Nat.mod_lt _ (by decide)

/-! ### Reading -/

/-- What the two kinds of tree node mean. -/
def LevelHolds (s : Model) (level : Nat) (xs : List Entry) : Level → Prop
  | .leaf found => found.Perm xs
  | .branch pivot children => maxLeaf < xs.length ∧ pivot < level ∧ children ≠ [] ∧
      (∀ a ∈ xs, ∀ b ∈ xs, Agree (pivot + 1) level a.key b.key) ∧
      (children.map Prod.fst).Nodup ∧ (∀ c ∈ children, c.1 < 16) ∧
      ∀ d < 16, Holds s pivot (children.get? d) (xs.filter fun e => digit pivot e.key = d)

theorem reads_leaf {s : Model} {layout : Layout} {level : Nat} {root : Stored} {xs : List Entry}
    {i : Nat} {h : Hash} {links : List Edge} (ne : xs ≠ []) (ok : ∀ e ∈ xs, e.Ok s)
    (link : root.link = .at i) (found : s.objects i = some (.node h links))
    (rest : links.Perm (xs.map fun e => (e.edge.link, e.child.link))) :
    Reads (readLevel (store layout) root) s (LevelHolds s level xs) := by
  unfold readLevel
  simp only [link]
  refine .bind (reads_node found).2 fun edges he => ?_
  subst he
  obtain ⟨order, orderPerm, rfl⟩ := perm_map rest rfl
  have ok : ∀ e ∈ order, e.Ok s := fun e he => ok e (orderPerm.mem_iff.mp he)
  cases order with
  | nil => exact absurd (List.nil_perm.mp orderPerm) ne
  | cons first others =>
    obtain ⟨_, _, a, atom, kind, _⟩ := ok first (by simp)
    simp only [List.map_cons, List.head?_cons]
    refine .bind (reads_atom? atom) fun b hb => ?_
    subst hb
    have : Reads ((((first :: others).map fun e => (e.edge.link, e.child.link)).mapM
        (readEntry (store layout)))) s (· = (first :: others).map id) := by
      refine Reads.mapM_map fun e he => ?_
      obtain ⟨edgeOk, childOk, b, batom, _, key⟩ := ok e he
      refine .bind (reads_atom? batom) fun c hc => ?_
      subst hc
      refine .bind (reads_stored edgeOk) fun x hx => ?_
      refine .bind (reads_stored childOk) fun y hy => .pure ?_
      subst hx hy
      cases e
      simp_all
    split
    · rename_i eq
      simp only [Option.some.injEq] at eq
      exact absurd (by rw [eq]) kind
    · refine .bind this fun found hf => .pure ?_
      subst hf
      simpa [LevelHolds] using orderPerm

theorem reads_branch {s : Model} {layout : Layout} {below : Nat} {root : Stored} {xs : List Entry}
    {i : Nat} {h : Hash} {links : List Edge} {parts : List (Stored × Nat × Stored)}
    (ne : xs ≠ []) (large : maxLeaf < xs.length) (link : root.link = .at i)
    (found : s.objects i = some (.node h links))
    (perm : links.Perm (parts.map fun p => (p.1.link, p.2.2.link)))
    (good : ∀ p ∈ parts, Children.Part s below p) (over : Children.Over (List.range 16) (parts.map Prod.snd))
    (children : ∀ d < 16, Holds s below (Children.get? (parts.map Prod.snd) d)
      (xs.filter fun e => digit below e.key = d)) :
    Reads (readLevel (store layout) root) s (LevelHolds s (below + 1) xs) := by
  unfold readLevel
  simp only [link]
  refine .bind (reads_node found).2 fun edges he => ?_
  subst he
  obtain ⟨order, orderPerm, rfl⟩ := perm_map perm rfl
  have good : ∀ p ∈ order, Children.Part s below p := fun p hp => good p (orderPerm.mem_iff.mp hp)
  have nodup := over.nodup List.nodup_range
  have small : ∀ p ∈ order, p.2.1 < 16 := fun p hp =>
    List.mem_range.mp (over.mem ((orderPerm.map Prod.snd).mem_iff.mp (List.mem_map_of_mem hp))).1
  cases order with
  | nil =>
    -- A branch has at least one child, because it has entries.
    exfalso
    have none := List.nil_perm.mp orderPerm
    subst none
    cases xs with
    | nil => exact ne rfl
    | cons x xs =>
      have empty := children _ (digit_lt below x.key)
      simp [Children.get?, Holds] at empty
  | cons first others =>
    simp only [List.map_cons, List.head?_cons]
    refine .bind (reads_atom? (good first (by simp)).atom) fun b hb => ?_
    subst hb
    have : Reads ((((first :: others).map fun p => (p.1.link, p.2.2.link)).mapM
        (readChild (store layout)))) s (· = (first :: others).map fun p => (16 * below + p.2.1, p.2.2)) := by
      refine Reads.mapM_map fun p hp => ?_
      refine .bind (reads_atom? (good p hp).atom) fun a ha => ?_
      subst ha
      simp only [branchAtom, Nat.toNat?_repr, Nat.toString_eq_repr]
      refine .bind (reads_stored (good p hp).child) fun x hx => .pure ?_
      simp [hx]
    simp only [branchAtom]
    refine .bind this fun found hf => ?_
    subst hf
    have div : ∀ p ∈ first :: others, (16 * below + p.2.1) / 16 = below := fun p hp => by
      have := small p hp; omega
    have mod : ((first :: others).map fun p => (16 * below + p.2.1, p.2.2)).map (fun c => (c.1 % 16, c.2)) =
        (first :: others).map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => by
        have := small p hp
        exact Prod.ext (show (16 * below + p.2.1) % 16 = p.2.1 by omega) rfl
    have all : ((first :: others).map fun p => (16 * below + p.2.1, p.2.2)).all
        (fun c => c.1 / 16 == (16 * below + first.2.1) / 16) = true := by
      simp only [List.all_eq_true, List.mem_map, beq_iff_eq]
      rintro _ ⟨p, hp, rfl⟩
      rw [div p hp, div first (by simp)]
    simp only [List.map_cons] at all mod ⊢
    rw [ite_eq_left all, div first (by simp), mod]
    refine .pure ?_
    have p := orderPerm.map Prod.snd
    refine ⟨large, by omega, by simp, fun _ _ _ _ j lo hi => absurd hi (by omega),
      (p.map Prod.fst).nodup_iff.mpr nodup, ?_, ?_⟩
    · intro c hc
      exact List.mem_range.mp (over.mem (p.mem_iff.mp hc)).1
    · intro d hd
      have := Children.get?_perm nodup p d
      simp only [List.map_cons] at this
      rw [this]
      exact children d hd

theorem reads_level {s : Model} {layout : Layout} {level : Nat} {root : Stored} {xs : List Entry}
    (h : Holds s level (some root) xs) :
    Reads (readLevel (store layout) root) s (LevelHolds s level xs) := by
  induction level with
  | zero =>
    unfold Holds at h
    obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h
    split at rest
    · exact reads_leaf ne ok link found rest
    · exact rest.elim
  | succ below ih =>
    have h' := h
    unfold Holds at h'
    obtain ⟨ne, valid, ok, i, hash, links, link, found, rest⟩ := h'
    split at rest
    · exact reads_leaf ne ok link found rest
    · rename_i large
      dsimp only at rest
      split at rest
      · rename_i shared
        refine (ih rest).weaken fun l hl => ?_
        cases l with
        | leaf found => exact hl
        | branch pivot children =>
          obtain ⟨large, lt, nonempty, agree, nodup, small, holds⟩ := hl
          refine ⟨large, by omega, nonempty, fun a ha b hb j lo hi => ?_, nodup, small, holds⟩
          by_cases top : j = below
          · subst top
            exact same_iff.mp shared _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
          · exact agree a ha b hb j lo (by omega)
      · obtain ⟨parts, perm, good, over, children⟩ := rest
        exact reads_branch ne (by omega) link found perm good over children

/-- Looking up a key always succeeds. It finds an entry exactly when there is one. -/
theorem reads_find? {s : Model} {layout : Layout} {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) (key : Hash) :
    Reads (find? (store layout) root key level) s fun
      | some e => e ∈ xs ∧ e.key = key
      | none => ∀ e ∈ xs, e.key ≠ key := by
  induction level using Nat.strongRecOn generalizing root xs with
  | ind level ih =>
  rw [find?.eq_def]
  cases root with
  | none => unfold Holds at h; subst h; exact .pure (by simp)
  | some root =>
    refine .bind (reads_level h) fun l hl => ?_
    cases l with
    | leaf found =>
      refine .pure ?_
      split
      · rename_i e he
        exact ⟨hl.mem_iff.mp (List.mem_of_find?_eq_some he), by simpa using List.find?_some he⟩
      · rename_i none
        intro e he
        simpa using List.find?_eq_none.mp none e (hl.mem_iff.mpr he)
    | branch pivot children =>
      obtain ⟨_, lt, _, _, _, _, holds⟩ := hl
      simp only [lt, ↓reduceDIte]
      refine (ih pivot lt (holds _ (digit_lt pivot key))).weaken fun r hr => ?_
      cases r with
      | some e => exact ⟨(List.mem_filter.mp hr.1).1, hr.2⟩
      | none =>
        intro e he eq
        exact hr e (List.mem_filter.mpr ⟨he, by simp [eq]⟩) eq

/-- Some key of the tree, which always exists. -/
theorem reads_anyKey {s : Model} {layout : Layout} {level : Nat} {root : Stored} {xs : List Entry}
    (h : Holds s level (some root) xs) :
    Reads (anyKey (store layout) root level) s fun k => ∃ e ∈ xs, e.key = k := by
  induction level using Nat.strongRecOn generalizing root xs with
  | ind level ih =>
  rw [anyKey.eq_def]
  refine .bind (reads_level h) fun l hl => ?_
  cases l with
  | leaf found =>
    cases found with
    | nil => exact absurd (List.nil_perm.mp hl) h.ne
    | cons e _ => exact .pure ⟨e, hl.mem_iff.mp (by simp), rfl⟩
  | branch pivot children =>
    obtain ⟨_, lt, nonempty, _, _, small, holds⟩ := hl
    cases children with
    | nil => exact absurd rfl nonempty
    | cons c rest =>
      obtain ⟨d, child⟩ := c
      simp only [lt, ↓reduceDIte]
      have get : Children.get? ((d, child) :: rest) d = some child := by simp [Children.get?]
      have := holds d (small (d, child) (by simp))
      rw [get] at this
      exact (ih pivot lt this).weaken fun k ⟨e, he, eq⟩ => ⟨e, (List.mem_filter.mp he).1, eq⟩
/-- Either all of the entries, or more than the limit. -/
def Enough (limit : Option Nat) (found xs : List Entry) : Prop :=
  found.Perm xs ∨ ∃ n, limit = some n ∧ n < found.length ∧ n < xs.length

/-- Splitting a list by digit and joining it again only reorders it. -/
theorem split_perm (f : α → Nat) : ∀ (ds : List Nat) (xs : List α), ds.Nodup → (∀ x ∈ xs, f x ∈ ds) →
    (ds.flatMap fun d => xs.filter fun x => f x = d).Perm xs
  | [], xs, _, all => by
    cases xs with
    | nil => simp
    | cons x xs => exact absurd (all x (by simp)) (by simp)
  | d :: ds, xs, nodup, all => by
    rw [List.nodup_cons] at nodup
    have rest := split_perm f ds (xs.filter fun x => !decide (f x = d)) nodup.2 (by
      intro x hx
      have := List.mem_filter.mp hx
      have := all x this.1
      simp_all)
    rw [List.flatMap_cons]
    refine List.Perm.trans (.append_left _ ?_) (List.filter_append_perm (fun x => decide (f x = d)) xs)
    refine List.Perm.trans (.of_eq ?_) rest
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : f x = k
    · have : k ≠ d := fun e => nodup.1 (e ▸ hk)
      simp [h, this]
    · simp [h]

theorem reads_gather {s : Model} {read : Stored → Run (List Entry)} {limit : Option Nat}
    {group : Nat → List Entry} : ∀ {children : Children} {found : List Entry},
    (∀ c ∈ children, Reads (read c.2) s fun ys => Enough limit ys (group c.1)) →
    Reads (gather read limit children found) s fun ys =>
      Enough limit ys (found ++ children.flatMap fun c => group c.1)
  | [], found, _ => .pure (.inl (by simp))
  | (d, child) :: rest, found, h => by
    unfold gather
    split
    · rename_i over
      obtain ⟨n, rfl, passed⟩ : ∃ n, limit = some n ∧ n < found.length := by
        cases limit with
        | none => simp at over
        | some n => exact ⟨n, rfl, by simpa using over⟩
      exact .pure (.inr ⟨n, rfl, passed, by simp only [List.length_append]; omega⟩)
    · refine .bind (h (d, child) (by simp)) fun zs hz => ?_
      refine (reads_gather (group := group) (found := zs ++ found) fun c hc => h c (by simp [hc])).weaken
        fun ys hy => ?_
      simp only [List.flatMap_cons]
      rcases hz with hz | ⟨n, rfl, hz, hg⟩
      · have same : (zs ++ found ++ rest.flatMap fun c => group c.1).Perm
            (found ++ (group d ++ rest.flatMap fun c => group c.1)) := by
          rw [← List.append_assoc]
          exact ((hz.append_right _).trans List.perm_append_comm).append_right _
        rcases hy with hy | ⟨n, rfl, hy, hx⟩
        · exact .inl (hy.trans same)
        · exact .inr ⟨n, rfl, hy, same.length_eq ▸ hx⟩
      · have hg : n < (group d).length := hg
        refine .inr ⟨n, rfl, ?_, by simp only [List.length_append]; omega⟩
        rcases hy with hy | ⟨m, eq, hy, _⟩
        · have := hy.length_eq
          simp only [List.length_append] at this
          omega
        · cases eq
          exact hy

/-- The children of a branch hold all of its entries between them. -/
theorem children_perm {s : Model} {below : Nat} {children : Children} {xs : List Entry}
    (nodup : (children.map Prod.fst).Nodup)
    (holds : ∀ d < 16, Holds s below (children.get? d) (xs.filter fun e => digit below e.key = d)) :
    (children.flatMap fun c => xs.filter fun e => digit below e.key = c.1).Perm xs := by
  have := split_perm (fun e : Entry => digit below e.key) (children.map Prod.fst) xs nodup (by
    intro x hx
    refine Classical.byContradiction fun missing => ?_
    have none : children.get? (digit below x.key) = none :=
      Children.get?_none fun c hc eq => missing (eq ▸ List.mem_map_of_mem hc)
    have empty := holds _ (digit_lt below x.key)
    rw [none] at empty
    unfold Holds at empty
    have : x ∈ ([] : List Entry) := empty ▸ List.mem_filter.mpr ⟨hx, by simp⟩
    simp at this)
  rwa [List.flatMap_map] at this


/-- Listing a tree always succeeds. Without a limit, it gives exactly the entries. -/
theorem reads_entries {s : Model} {layout : Layout} {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) (limit : Option Nat) :
    Reads (entries (store layout) root limit level) s fun ys => Enough limit ys xs := by
  induction level using Nat.strongRecOn generalizing root xs with
  | ind level ih =>
  rw [entries.eq_def]
  cases root with
  | none => unfold Holds at h; subst h; exact .pure (.inl (.refl _))
  | some root =>
    refine .bind (reads_level h) fun l hl => ?_
    cases l with
    | leaf found => exact .pure (.inl hl)
    | branch pivot children =>
      obtain ⟨_, lt, _, _, nodup, small, holds⟩ := hl
      simp only [lt, ↓reduceDIte]
      have perm := children_perm nodup holds
      refine (reads_gather (group := fun d => xs.filter fun e => digit pivot e.key = d) ?_).weaken fun ys hy => ?_
      · intro c hc
        have := holds c.1 (small c hc)
        rw [(Children.get?_iff nodup).mpr hc] at this
        exact ih pivot lt this
      · rw [List.nil_append] at hy
        rcases hy with hy | ⟨n, rfl, hy, hx⟩
        · exact .inl (hy.trans perm)
        · exact .inr ⟨n, rfl, hy, perm.length_eq ▸ hx⟩

theorem prefixed_nil (level : Nat) (key : Hash) : prefixed level [] key = true := by
  cases level <;> rfl

theorem prefixed_append : ∀ (level : Nat) (qs rs : List Nat) (key : Hash), qs.length ≤ level →
    prefixed level (qs ++ rs) key = (prefixed level qs key && prefixed (level - qs.length) rs key)
  | level, [], rs, key, _ => by simp [prefixed_nil]
  | 0, _ :: _, _, _, h => by simp at h
  | below + 1, q :: qs, rs, key, h => by
    simp only [List.cons_append, prefixed, List.length_cons, Nat.add_sub_add_right]
    rw [prefixed_append below qs rs key (by simp at h; omega), Bool.and_assoc]

theorem prefixed_take : ∀ (level : Nat) (ps : List Nat) (n : Nat) (key : Hash),
    prefixed level ps key = true → prefixed level (ps.take n) key = true
  | _, [], _, _, _ => by simp [prefixed_nil]
  | _, _ :: _, 0, _, _ => by simp [prefixed_nil]
  | 0, _ :: _, _ + 1, _, h => by simp [prefixed] at h
  | below + 1, _ :: ps, n + 1, key, h => by
    simp only [prefixed, Bool.and_eq_true, List.take_succ_cons] at h ⊢
    exact ⟨h.1, prefixed_take below ps n key h.2⟩

/-- Whether a key starts with some digits depends only on those digits. -/
theorem prefixed_agree {lo : Nat} {a b : Hash} : ∀ {level : Nat} (qs : List Nat), Agree lo level a b →
    lo + qs.length ≤ level → prefixed level qs a = prefixed level qs b
  | _, [], _, _ => by simp [prefixed_nil]
  | 0, _ :: _, _, h => by simp at h
  | below + 1, _ :: qs, agree, h => by
    simp only [List.length_cons] at h
    simp only [prefixed]
    rw [agree below (by omega) (by omega),
      prefixed_agree qs (agree.mono (Nat.le_refl _) (by omega)) (by omega)]

/-- Listing under a prefix always succeeds, and gives exactly the entries whose keys start with it. -/
theorem reads_under {s : Model} {layout : Layout} {level : Nat} {root : Option Stored} {xs : List Entry}
    (h : Holds s level root xs) (digits : List Nat) :
    Reads (under (store layout) root digits level) s fun ys =>
      ys.Perm (xs.filter fun e => prefixed level digits e.key) := by
  induction level using Nat.strongRecOn generalizing root xs digits with
  | ind level ih =>
  have all : ∀ (l : Nat) (ys : List Entry), ys.filter (fun e => prefixed l [] e.key) = ys := fun l ys =>
    List.filter_eq_self.mpr fun e _ => by rw [prefixed_nil]
  rw [under.eq_def]
  cases digits with
  | nil =>
    refine (reads_entries h none).weaken fun ys hy => ?_
    rcases hy with hy | ⟨_, eq, _⟩
    · rw [all]; exact hy
    · cases eq
  | cons d ds =>
    cases root with
    | none => unfold Holds at h; subst h; exact .pure (by simp)
    | some root =>
      refine .bind (reads_level h) fun l hl => ?_
      cases l with
      | leaf found => exact .pure (hl.filter _)
      | branch pivot children =>
        obtain ⟨_, lt, _, agree, nodup, small, holds⟩ := hl
        simp only [lt, ↓reduceDIte]
        -- Whether the digits that every key here shares match.
        have shared : Reads (sharedMatch (store layout) root level ((d :: ds).take (level - 1 - pivot))) s
            fun b => ∀ e ∈ xs, prefixed level ((d :: ds).take (level - 1 - pivot)) e.key = b := by
          unfold sharedMatch
          split
          · rename_i empty
            exact .pure fun e _ => by rw [List.isEmpty_iff.mp empty, prefixed_nil]
          · refine .bind (reads_anyKey h) fun k ⟨e0, he0, eq⟩ => .pure fun e he => ?_
            subst eq
            exact prefixed_agree _ (agree e he e0 he0) (by simp only [List.length_take]; omega)
        refine .bind shared fun b hb => ?_
        cases b with
        | false =>
          refine .pure (.of_eq (List.filter_eq_nil_iff.mpr fun e he hp => ?_).symm)
          have := prefixed_take _ _ (level - 1 - pivot) _ hp
          rw [hb e he] at this
          cases this
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i rest
            have take : (d :: ds).take (level - 1 - pivot) = d :: ds :=
              List.take_of_length_le (List.drop_eq_nil_iff.mp rest)
            refine (reads_entries h none).weaken fun ys hy => ?_
            rcases hy with hy | ⟨_, eq, _⟩
            · refine hy.trans (.of_eq (List.filter_eq_self.mpr fun e he => ?_).symm)
              rw [← take]; exact hb e he
            · cases eq
          · rename_i d' ds' rest
            have long : level - 1 - pivot < (d :: ds).length := by
              have := congrArg List.length rest
              simp only [List.length_drop, List.length_cons] at this ⊢
              omega
            have parts : (d :: ds).take (level - 1 - pivot) ++ d' :: ds' = d :: ds := by
              rw [← rest, List.take_append_drop]
            have len : ((d :: ds).take (level - 1 - pivot)).length = level - 1 - pivot := by
              rw [List.length_take]; omega
            have key : ∀ e ∈ xs,
                prefixed level (d :: ds) e.key = (digit pivot e.key == d' && prefixed pivot ds' e.key) := by
              intro e he
              have := prefixed_append level ((d :: ds).take (level - 1 - pivot)) (d' :: ds') e.key (by omega)
              rw [parts, hb e he, Bool.true_and, len, show level - (level - 1 - pivot) = pivot + 1 by omega] at this
              rw [this]; rfl
            have filtered : xs.filter (fun e => prefixed level (d :: ds) e.key) =
                (xs.filter fun e => digit pivot e.key = d').filter fun e => prefixed pivot ds' e.key := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro e he
              rw [key e he]
              exact Bool.and_comm _ _
            rw [filtered]
            by_cases inside : d' < 16
            · exact ih pivot lt (holds d' inside) ds'
            · have missing : children.get? d' = none :=
                Children.get?_none fun c hc eq => inside (eq ▸ small c hc)
              rw [missing]
              refine (ih pivot lt (root := none) (xs := []) (by simp [Holds]) ds').weaken fun ys hy => ?_
              have empty : xs.filter (fun e => digit pivot e.key = d') = [] := by
                rw [List.filter_eq_nil_iff]
                intro e _ hp
                have := digit_lt pivot e.key
                simp only [decide_eq_true_eq] at hp
                exact inside (hp ▸ this)
              rw [empty]
              simpa using hy
/-! ### Writing -/

theorem meets_makeChildren {below : Nat} {make : Nat → Run (Option Stored)} {group : Nat → List Entry} :
    ∀ {ds : List Nat} {s : Model}, ds.Nodup →
    (∀ d ∈ ds, ∀ t, t.Good → s.Le t → Meets (make d) t fun r u => Holds u below r (group d)) →
    Meets (makeChildren make ds) s fun children t =>
      children.Over ds ∧ ∀ d ∈ ds, Holds t below (children.get? d) (group d)
  | [], _, _, _ => .pure fun _ => ⟨rfl, by simp⟩
  | d :: ds, s, nodup, h => by
    rw [List.nodup_cons] at nodup
    unfold makeChildren
    refine .bind (fun good => h d (by simp) s good (.refl _) good) fun child t _ le hchild => ?_
    refine .bind (meets_makeChildren (group := group) nodup.2 fun k hk u good le' =>
      h k (by simp [hk]) u good (le.trans le')) fun rest u _ le' hrest => ?_
    obtain ⟨over, holds⟩ := hrest
    have absent : Children.get? rest d = none :=
      Children.get?_none fun c hc eq => nodup.1 (eq ▸ (over.mem hc).1)
    cases child with
    | none =>
      refine .pure fun _ => ⟨?_, fun k hk => ?_⟩
      · rw [Children.Over, List.filterMap_cons]
        simp only [absent, Option.map_none]
        exact over
      · rcases List.mem_cons.mp hk with rfl | hk
        · rw [absent]; exact hchild.mono le'
        · exact holds k hk
    | some child =>
      have other : ∀ k ∈ ds, Children.get? ((d, child) :: rest) k = Children.get? rest k := by
        intro k hk
        have ne : d ≠ k := fun eq => nodup.1 (eq ▸ hk)
        rw [Children.get?_cons, ite_eq_right ne]
      refine .pure fun _ => ⟨?_, fun k hk => ?_⟩
      · rw [Children.Over, List.filterMap_cons, Children.get?_cons, ite_eq_left rfl]
        simp only [Option.map_some, List.cons.injEq, true_and]
        rw [filterMap_congr' fun k hk => by rw [other k hk]]
        exact over
      · rcases List.mem_cons.mp hk with rfl | hk
        · rw [Children.get?_cons, ite_eq_left rfl]; exact hchild.mono le'
        · rw [other k hk]; exact holds k hk

theorem meets_putBranch {s : Model} {layout : Layout} {below : Nat} {children : Children} {xs : List Entry}
    {older : Option Nat} (large : maxLeaf < xs.length) (ok : ∀ e ∈ xs, e.Ok s)
    (split : same below (xs.map Entry.key) = false) (over : children.Over (List.range 16))
    (holds : ∀ d < 16, Holds s below (children.get? d) (xs.filter fun e => digit below e.key = d)) :
    Meets (putBranch (store layout) below children older) s fun r t => Holds t (below + 1) r xs := by
  have valid : ∀ c ∈ children, s.Valid c.2 := by
    intro c hc
    have mem := over.mem hc
    have := holds c.1 (List.mem_range.mp mem.1)
    rw [mem.2] at this
    exact this.valid
  unfold putBranch
  refine .bind (Meets.mapM (post := fun (c : Nat × Stored) (e : Stored × Stored) t =>
    e.2 = c.2 ∧ Children.Part t below (e.1, c)) ?_ ?_) fun edges t _ le hedges => ?_
  · rintro x y t u le ⟨eq, part⟩
    exact ⟨eq, le.valid part.edge, part.hash, le.atomAt? part.atom, le.valid part.child⟩
  · rintro ⟨d, child⟩ hc t _ le
    refine .bind meets_putAtom fun a u _ le' ha => .pure fun _ => ?_
    exact ⟨rfl, ha.1, ha.2.1, ha.2.2, (le.trans le').valid (valid _ hc)⟩
  obtain ⟨pairs, rfl, rfl, all⟩ := hedges
  refine .bind (meets_putNode ?_) fun r u _ le' hr => .pure fun _ => ?_
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have := all p hp
    exact ⟨this.2.edge, this.1 ▸ this.2.child⟩
  · obtain ⟨validr, _, i, links, link, found, perm⟩ := hr
    unfold Holds
    refine ⟨by rintro rfl; simp at large, validr, fun e he => (ok e he).mono (le.trans le'),
      i, _, links, link, found, ?_⟩
    rw [ite_eq_right (by omega)]
    dsimp only
    rw [ite_eq_right (by simp [split])]
    have same : (pairs.map fun p => (p.2.1, p.1)).map Prod.snd = pairs.map Prod.fst := by
      rw [List.map_map]; rfl
    refine ⟨pairs.map fun p => (p.2.1, p.1), ?_, ?_, ?_, ?_⟩
    · refine perm.trans (.of_eq ?_)
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => by simp [(all p hp).1]
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := (all p hp).2
      exact ⟨le'.valid this.edge, this.hash, le'.atomAt? this.atom, le'.valid this.child⟩
    · rw [same]; exact over
    · rw [same]; exact fun d hd => (holds d hd).mono (le.trans le')
theorem meets_leaf {s : Model} {layout : Layout} {level : Nat} {xs : List Entry} {older : Option Nat}
    (ne : xs ≠ []) (small : xs.length ≤ maxLeaf) (ok : ∀ e ∈ xs, e.Ok s) :
    Meets (do return some (← (store layout).putNode (xs.map fun e => (e.edge, e.child)) older)) s
      fun r t => Holds t level r xs := by
  refine .bind (meets_putNode ?_) fun r t _ le hr => .pure fun _ => ?_
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨(ok x hx).1, (ok x hx).2.1⟩
  · obtain ⟨valid, _, i, links, link, found, perm⟩ := hr
    unfold Holds
    refine ⟨ne, valid, fun e he => (ok e he).mono le, i, _, links, link, found, ?_⟩
    rw [ite_eq_left small]
    rwa [List.map_map] at perm


/-- Building gives the one correct tree. -/
theorem meets_build {s : Model} {layout : Layout} {level : Nat} {xs : List Entry} {older : Option Nat}
    (ok : ∀ e ∈ xs, e.Ok s) :
    Meets (build (store layout) xs older level) s fun r t => Holds t level r xs := by
  induction level generalizing s xs older with
  | zero =>
    rw [build.eq_def]
    split
    · rename_i empty
      exact .pure fun _ => by unfold Holds; simpa using empty
    · rename_i ne
      split
      · rename_i small
        exact meets_leaf (by simpa using ne) small ok
      · exact .fail
  | succ below ih =>
    rw [build.eq_def]
    split
    · rename_i empty
      exact .pure fun _ => by unfold Holds; simpa using empty
    · rename_i ne
      split
      · rename_i small
        exact meets_leaf (by simpa using ne) small ok
      · rename_i large
        dsimp only
        split
        · rename_i shared
          exact (ih ok).weaken fun r t _ _ hr => (Holds.succ_iff shared).mpr hr
        · rename_i shared
          refine .bind (meets_makeChildren (below := below)
            (group := fun d => xs.filter fun e => digit below e.key = d) List.nodup_range ?_)
            fun children t _ le h => ?_
          · intro d hd t _ le
            rw [buckets_get _ _ (List.mem_range.mp hd)]
            exact ih fun e he => (ok e (List.mem_filter.mp he).1).mono le
          · exact meets_putBranch (by omega) (fun e he => (ok e he).mono le) (by simpa using shared) h.1
              fun d hd => h.2 d (List.mem_range.mpr hd)
theorem edited_eq (remove : List Hash) (add old : List Entry) :
    edited remove add old = old.filter (fun e => decide (e.key ∉ remove ∧ e.key ∉ add.map Entry.key)) ++ add := by
  simp only [edited]
  congr 1
  apply List.filter_congr
  intro e _
  rw [Bool.eq_iff_iff]
  simp [Std.HashSet.contains_ofList]

theorem edited_perm {remove : List Hash} {add old old' : List Entry} (h : old.Perm old') :
    (edited remove add old).Perm (edited remove add old') := by
  unfold edited
  exact (h.filter _).append_right _

/-- One child's part of an update is the same update, limited to that child's keys. -/
theorem edited_filter (remove : List Hash) (add old : List Entry) (below d : Nat) :
    (edited remove add old).filter (fun e => digit below e.key = d) =
      edited (remove.filter fun k => digit below k = d) (add.filter fun e => digit below e.key = d)
        (old.filter fun e => digit below e.key = d) := by
  rw [edited_eq, edited_eq, List.filter_append, List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_filter, List.mem_map, not_and, not_exists]
  constructor
  · rintro ⟨here, notRemoved, notAdded⟩
    exact ⟨⟨fun h => absurd h notRemoved, fun x hx => notAdded x hx.1⟩, here⟩
  · rintro ⟨⟨notRemoved, notAdded⟩, here⟩
    exact ⟨here, fun h => notRemoved h here, fun x hx eq => notAdded x ⟨hx, by rw [eq]; exact here⟩ eq⟩


/-- If a branch would have one child, the tree is that child. -/
theorem holds_one {t : Model} {below d : Nat} {c : Stored} {xs : List Entry} (hd : d < 16)
    (holds : ∀ k < 16, Holds t below (Children.get? [(d, c)] k) (xs.filter fun e => digit below e.key = k)) :
    Holds t (below + 1) (some c) xs := by
  have only : ∀ e ∈ xs, digit below e.key = d := by
    intro e he
    refine Classical.byContradiction fun ne => ?_
    have := holds _ (digit_lt below e.key)
    rw [Children.get?_none fun x hx => by simp at hx; subst hx; exact fun h => ne h.symm] at this
    unfold Holds at this
    have : e ∈ ([] : List Entry) := this ▸ List.mem_filter.mpr ⟨he, by simp⟩
    simp at this
  have all : xs.filter (fun e => digit below e.key = d) = xs :=
    List.filter_eq_self.mpr fun e he => by simp [only e he]
  have := holds d hd
  rw [all] at this
  rw [Holds.succ_iff (same_of_digit only)]
  simpa [Children.get?] using this

/-- Two children, each with entries, mean that the keys differ in this digit. -/
theorem split_two {t : Model} {below : Nat} {a b : Nat × Stored} {rest : Children} {xs : List Entry}
    (nodup : ((a :: b :: rest).map Prod.fst).Nodup) (over : Children.Over (List.range 16) (a :: b :: rest))
    (holds : ∀ d < 16, Holds t below (Children.get? (a :: b :: rest) d) (xs.filter fun e => digit below e.key = d)) :
    same below (xs.map Entry.key) = false := by
  have nonempty : ∀ c ∈ a :: b :: rest, ∃ e ∈ xs, digit below e.key = c.1 := by
    intro c hc
    have mem := over.mem hc
    have := holds c.1 (List.mem_range.mp mem.1)
    rw [mem.2] at this
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ this.ne
    exact ⟨e, (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  obtain ⟨ea, ha, da⟩ := nonempty a (by simp)
  obtain ⟨eb, hb, db⟩ := nonempty b (by simp)
  have ne : a.1 ≠ b.1 := fun h => (List.nodup_cons.mp nodup).1 (by simp [h])
  cases shared : same below (xs.map Entry.key) with
  | false => rfl
  | true =>
    exfalso
    apply ne
    rw [← da, ← db]
    exact same_iff.mp shared _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)

/-- Updating each child of a branch gives the one correct tree for the edited entries. -/
theorem meets_spread {s : Model} {layout : Layout} {below : Nat} {children : Children}
    {child : Option Stored → List Hash → List Entry → Run (Option Stored)}
    {xs : List Entry} {remove : List Hash} {add : List Entry} {older : Option Nat}
    (ok : ∀ e ∈ edited remove add xs, e.Ok s)
    (each : ∀ d < 16, ∀ t, t.Good → s.Le t →
      Meets (child (children.get? d) (remove.filter fun k => digit below k = d)
        (add.filter fun e => digit below e.key = d)) t
        fun r u => Holds u below r ((edited remove add xs).filter fun e => digit below e.key = d)) :
    Meets (spread (store layout) child below children remove add older) s fun r t =>
      Holds t (below + 1) r (edited remove add xs) := by
  unfold spread
  refine .bind (meets_makeChildren (below := below)
    (group := fun d => (edited remove add xs).filter fun e => digit below e.key = d)
    List.nodup_range ?_) fun next t _ le hnext => ?_
  · intro d hd u good le
    have hd := List.mem_range.mp hd
    rw [buckets_get _ _ hd, buckets_get _ _ hd]
    exact each d hd u good le
  · obtain ⟨over, hnext⟩ := hnext
    have hnext := fun d (hd : d < 16) => hnext d (List.mem_range.mpr hd)
    have nodup := over.nodup List.nodup_range
    have okNow : ∀ e ∈ edited remove add xs, e.Ok t := fun e he => (ok e he).mono le
    have perm := children_perm nodup hnext
    refine .bind (reads_gather (limit := some maxLeaf)
      (group := fun d => (edited remove add xs).filter fun e => digit below e.key = d)
      fun c hc => ?_).meets fun rest u _ _ hrest => ?_
    · have mem := over.mem hc
      have := hnext c.1 (List.mem_range.mp mem.1)
      rw [mem.2] at this
      exact reads_entries this _
    · obtain ⟨rfl, hrest⟩ := hrest
      rw [List.nil_append] at hrest
      split
      · rename_i small
        rcases hrest with hrest | ⟨n, eq, over, _⟩
        · have all := hrest.trans perm
          refine (meets_build fun e he => okNow e (all.mem_iff.mp he)).weaken fun r v _ _ hr => ?_
          exact hr.perm all
        · cases eq; omega
      · rename_i large
        have large : maxLeaf < (edited remove add xs).length := by
          rcases hrest with hrest | ⟨n, eq, _, over⟩
          · have := (hrest.trans perm).length_eq
            omega
          · cases eq
            have := perm.length_eq
            omega
        rcases next with _ | ⟨⟨d, c⟩, _ | ⟨b, others⟩⟩
        · exfalso
          have := perm.length_eq
          simp at this
          omega
        · exact .pure fun _ => holds_one (List.mem_range.mp (over.mem (List.mem_singleton_self _)).1) hnext
        · exact meets_putBranch large okNow (split_two nodup over hnext) over hnext

/-- Updating gives the one correct tree for the edited entries, exactly as building it would. -/
theorem meets_update {s : Model} {layout : Layout} {level : Nat} {root : Option Stored} {xs : List Entry}
    {remove : List Hash} {add : List Entry} (h : Holds s level root xs) (ok : ∀ e ∈ add, e.Ok s) :
    Meets (update (store layout) root remove add level) s fun r t => Holds t level r (edited remove add xs) := by
  have okEdited : ∀ {s : Model} {xs : List Entry}, (∀ e ∈ xs, e.Ok s) → ∀ {remove : List Hash}
      {add : List Entry}, (∀ e ∈ add, e.Ok s) → ∀ e ∈ edited remove add xs, e.Ok s := by
    intro s xs hxs remove add hadd e he
    rw [edited_eq] at he
    rcases List.mem_append.mp he with he | he
    · exact hxs e (List.mem_filter.mp he).1
    · exact hadd e he
  induction level using Nat.strongRecOn generalizing s root xs remove add with
  | ind level ih =>
  rw [update.eq_def]
  split
  · rename_i empty
    have unchanged : edited remove add xs = xs := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
      simp [edited_eq, empty.1, empty.2]
    exact .pure fun _ => by rw [unchanged]; exact h
  · cases root with
    | none =>
      unfold Holds at h
      subst h
      simpa [edited_eq] using meets_build ok
    | some root =>
      refine .bind (reads_level h).meets fun l t _ _ hl => ?_
      obtain ⟨rfl, hl⟩ := hl
      cases l with
      | leaf found =>
        have perm := edited_perm (remove := remove) (add := add) hl
        refine (meets_build fun e he => okEdited h.ok ok e (perm.mem_iff.mp he)).weaken fun r u _ _ hr => ?_
        exact hr.perm perm
      | branch pivot children =>
        obtain ⟨_, lt, _, agree, _, _, holds⟩ := hl
        cases level with
        | zero => omega
        | succ below =>
        have each : ∀ (cs : Children),
            (∀ d < 16, Holds t below (cs.get? d) (xs.filter fun e => digit below e.key = d)) →
            ∀ d < 16, ∀ u, u.Good → t.Le u →
              Meets (update (store layout) (cs.get? d) (remove.filter fun k => digit below k = d)
                (add.filter fun e => digit below e.key = d) below) u
                fun r v => Holds v below r ((edited remove add xs).filter fun e => digit below e.key = d) := by
          intro cs hcs d hd u _ le
          rw [edited_filter]
          exact ih below (by omega) ((hcs d hd).mono le) (fun e he => (ok e (List.mem_filter.mp he).1).mono le)
        by_cases top : pivot = below
        · subst top
          simp only [↓reduceIte]
          exact meets_spread (okEdited h.ok ok) (each children holds)
        · have lt' : pivot < below := by omega
          simp only [top, lt', ↓reduceIte, ↓reduceDIte]
          refine .bind (reads_anyKey h).meets fun k u _ _ hk => ?_
          obtain ⟨rfl, e0, he0, rfl⟩ := hk
          have agreeXs : ∀ e ∈ xs, Agree (pivot + 1) (below + 1) e.key e0.key := fun e he => agree e he e0 he0
          split
          · rename_i addAgree
            have agreeAdd : ∀ e ∈ add, Agree (pivot + 1) (below + 1) e.key e0.key :=
              fun e he => agrees_iff.mp (List.all_eq_true.mp addAgree e he)
            have down := (Holds.lift agreeXs (by omega)).mp h
            refine (ih (pivot + 1) (by omega) down ok).weaken fun r t _ _ hr => ?_
            refine (Holds.lift (k := e0.key) ?_ (by omega)).mpr hr
            intro e he
            rw [edited_eq] at he
            rcases List.mem_append.mp he with he | he
            · exact agreeXs e (List.mem_filter.mp he).1
            · exact agreeAdd e he
          · have digitXs : ∀ e ∈ xs, digit below e.key = digit below e0.key :=
              fun e he => agreeXs e he below (by omega) (by omega)
            have here := (Holds.succ_iff (same_of_digit digitXs)).mp h
            refine meets_spread (okEdited h.ok ok) (each _ fun d hd => ?_)
            by_cases eq : digit below e0.key = d
            · subst eq
              have : xs.filter (fun e => digit below e.key = digit below e0.key) = xs :=
                List.filter_eq_self.mpr fun e he => by simp [digitXs e he]
              rw [this]
              simpa [Children.get?] using here
            · have : xs.filter (fun e => digit below e.key = d) = [] :=
                List.filter_eq_nil_iff.mpr fun e he hd' => eq (by rw [← digitXs e he]; simpa using hd')
              rw [this]
              simp [Children.get?, eq, Holds]
/-- However a tree was reached, its hash is the one that its contents must have. -/
theorem update_hash {layout : Layout} {s t : Model} {level : Nat} {root r : Option Stored} {xs : List Entry}
    {remove : List Hash} {add : List Entry} (good : s.Good) (h : Holds s level root xs)
    (ok : ∀ e ∈ add, e.Ok s) (updated : update (store layout) root remove add level s = .ok (r, t)) :
    r.map Stored.hash = rootHash level ((edited remove add xs).map Entry.keyed) := by
  obtain ⟨goodt, _, holds⟩ := meets_update h ok good r t updated
  exact holds.hash goodt

end PuddingDB.Tree
