import PuddingDB.File
import PuddingDB.Record
import Std.Data.HashMap

/-! An append-only file of content-addressed nodes. Links are distances back in the file.

Page 0 holds the file's ID. Pages 1 and 2 hold two copies of the only changeable record, which is
updated one copy at a time. Nodes follow, and nothing before the committed length ever changes. -/

namespace PuddingDB.Log
open Merkle

def maxDepth := 16

/-! ### The index used by writers

Open addressing, with 16-byte slots holding part of a hash and an offset. It only suggests where a hash
may be, and the contents are always compared. If its header does not match the log, it is rebuilt. -/

structure Index where
  private path : System.FilePath
  private file : IO.Ref File
  private capacity : IO.Ref Nat
  private count : IO.Ref Nat

private def indexHeader := 64
private def indexMagic : UInt64 := 0x5055444458000001
private def prefixOf (h : Hash) : UInt64 := (h >>> 192).toUInt64
private def slotAt (i : Nat) : UInt64 := (indexHeader + 16 * i).toUInt64

private def Index.create (path : System.FilePath) (capacity : Nat) : IO Index := do
  let file ← File.open path (writable := true)
  file.truncate 0
  file.truncate (slotAt capacity)
  return ⟨path, ← IO.mkRef file, ← IO.mkRef capacity, ← IO.mkRef 0⟩

/-- Visit a hash's slots in order, until `f` returns a result or there is an empty slot. -/
private def Index.probe (ix : Index) (key : UInt64) (f : UInt64 → Option α) : IO (Except Nat α) := do
  let capacity ← ix.capacity.get
  let file ← ix.file.get
  let mut i := key.toNat % capacity
  for _ in [0:capacity] do
    let slot ← file.read (slotAt i) 16
    unless slot.size == 16 do throw (IO.userError "the index is cut short")
    let offset := getWord slot 8
    if offset == 0 then return .error i
    if getWord slot 0 == key then
      if let some result := f offset then return .ok result
    i := (i + 1) % capacity
  throw (IO.userError "the index is full")

private def Index.put (ix : Index) (key offset : UInt64) : IO Unit := do
  match ← ix.probe key fun known => if known == offset then some () else none with
  | .ok () => return
  | .error i =>
    (← ix.file.get).write (slotAt i) (putWord (putWord .empty key) offset)
    ix.count.modify (· + 1)

private def Index.grow (ix : Index) : IO Unit := do
  let capacity ← ix.capacity.get
  let old ← ix.file.get
  let temporary := ix.path.addExtension "writing"
  let next ← Index.create temporary (capacity * 2)
  let mut i := 0
  while i < capacity do
    let chunk ← old.read (slotAt i) (16 * 4096)
    for j in [0:min (chunk.size / 16) (capacity - i)] do
      let offset := getWord chunk (16 * j + 8)
      if offset != 0 then next.put (getWord chunk (16 * j)) offset
    i := i + 4096
  IO.FS.rename temporary ix.path
  ix.file.set (← next.file.get)
  ix.capacity.set (capacity * 2)
  ix.count.set (← next.count.get)

def Index.insert (ix : Index) (h : Hash) (offset : Nat) : IO Unit := do
  if (← ix.count.get) * 2 ≥ (← ix.capacity.get) then ix.grow
  ix.put (prefixOf h) offset.toUInt64

/-! ### The log -/

private def page := 4096
def dataStart := 3 * page
/-- Format 6 skips the tree levels at which all keys have the same digit. Format 5 had a node for every
level, and format 4 placed pointers by the hash of their names. -/
private def magicBase : UInt64 := 0x5055444400000000
/-- The format this version writes. A change to how anything is placed or encoded needs a new number, an
upgrade from the older one in `Upgrade`, and a fixture written by the older program (`tests/fixtures`). -/
def currentFormat : Nat := 6
/-- Formats this version can read in order to upgrade them, but not use. -/
def olderFormats : List Nat := [4, 5]
private def logMagic : UInt64 := magicBase + currentFormat.toUInt64

/-- The only record that changes. `commit` is 0 before the first commit. -/
structure Tip where
  sequence : Nat
  length : Nat
  commit : Nat
  hash : Hash
  deriving DecidableEq, Inhabited, Repr

structure Node where
  hash : Hash
  depth : Nat
  edges : List Edge
  deriving Inhabited

/-- A record after its fallbacks are resolved. -/
inductive Entry where
  | atom (atom : Atom)
  | node (node : Node)
  deriving Inhabited

structure Log where
  private file : File
  private id : UInt64
  private index : Option Index
  private tipRef : IO.Ref Tip
  /-- Nodes added since the last commit. They are in memory only. -/
  private pending : IO.Ref ByteArray
  private fresh : IO.Ref (Std.HashMap Hash Nat)
  private blocks : IO.Ref (Std.HashMap Nat ByteArray)
  /-- Records that this log has decoded, so that each one is decoded only once. -/
  private entries : IO.Ref (Std.HashMap Nat Entry)
  private atoms : IO.Ref (Std.HashMap Atom Hash)
  /-- Set while publishing, and left set if that fails. The file may then hold either version, so
  carrying on could overwrite data that it needs. -/
  private uncertain : IO.Ref Bool
  /-- The format of the file. Only a log in the current format can be written or queried. -/
  format : Nat

def Log.tip (log : Log) : IO Tip := do
  if ← log.uncertain.get then throw (IO.userError "a commit may not have finished, so reopen the database")
  log.tipRef.get

private def corrupt (message : String) : IO α := throw (IO.userError s!"damaged database: {message}")

private def Tip.encode (id : UInt64) (tip : Tip) : ByteArray :=
  let body := putHash (putWord (putWord (putWord (putWord .empty id) tip.sequence.toUInt64)
    tip.length.toUInt64) tip.commit.toUInt64) tip.hash
  putHash body (sha256 body)

private def Tip.decode? (id : UInt64) (bytes : ByteArray) : Option Tip := do
  guard (bytes.size == 96)
  guard (getHash bytes 64 == sha256 (bytes.extract 0 64) && getWord bytes 0 == id)
  return ⟨(getWord bytes 8).toNat, (getWord bytes 16).toNat, (getWord bytes 24).toNat, getHash bytes 32⟩

private def tipPage (sequence : Nat) : UInt64 := (page * (1 + sequence % 2)).toUInt64

private def blockSize := 65536

/-- Committed bytes come from the file. Newer ones come from memory. -/
private def Log.bytes (log : Log) (offset size : Nat) : IO ByteArray := do
  let length := (← log.tip).length
  if offset ≥ length then return (← log.pending.get).extract (offset - length) (offset - length + size)
  let mut out := ByteArray.empty
  let mut at' := offset
  let stop := min length (offset + size)
  while at' < stop do
    let number := at' / blockSize
    let block ← match (← log.blocks.get)[number]? with
      | some block => pure block
      | none =>
        let start := number * blockSize
        let block ← log.file.read start.toUInt64 (min blockSize (length - start)).toUSize
        log.blocks.modify (·.insert number block)
        pure block
    let start := at' % blockSize
    let next := min block.size (start + (stop - at'))
    if next ≤ start then corrupt "the file is cut short"
    out := out ++ block.extract start next
    at' := at' + (next - start)
  return out

/-- Read the record at an offset, and return the offset where it ends. -/
def Log.record (log : Log) (offset : Nat) : IO (Record × Nat) := do
  let length := (← log.tip).length
  let added := (← log.pending.get).size
  let stop := if offset < length then length else length + added
  unless dataStart ≤ offset && offset < stop do corrupt s!"there is no record at {offset}"
  let mut size := 256
  repeat
    let bytes ← log.bytes offset (min size (stop - offset))
    if let some (record, used) := ((Record.decode offset).run bytes).run 0 then return (record, offset + used)
    if size ≥ stop - offset then break
    size := size * 8
  corrupt s!"unreadable record at {offset}"

partial def Log.entry (log : Log) (offset : Nat) : IO Entry := do
  if let some entry := (← log.entries.get)[offset]? then return entry
  let entry ← match (← log.record offset).1 with
    | .atom a => pure (.atom a)
    | .full hash edges => pure (.node ⟨hash, 0, edges⟩)
    | .fallback hash depth older delta =>
      let .node base ← log.entry older | corrupt s!"expected a node at {older}"
      unless depth == base.depth + 1 && depth ≤ maxDepth do corrupt s!"bad fallback at {offset}"
      pure (.node ⟨hash, depth, delta.apply base.edges⟩)
  log.entries.modify (·.insert offset entry)
  return entry

def Log.node (log : Log) (offset : Nat) : IO Node := do
  let .node node ← log.entry offset | corrupt s!"expected a node at {offset}"
  return node

/-- Return a link's atom, or `none` if it refers to a node. -/
def Log.atom? (log : Log) : Link → IO (Option Atom)
  | .atom a => return some a
  | .at offset => return match ← log.entry offset with
    | .atom a => some a
    | .node _ => none

def Log.atomHash (log : Log) (a : Atom) : IO Hash := do
  if let some h := (← log.atoms.get)[a]? then return h
  let h := Merkle.atomHash a
  log.atoms.modify (·.insert a h)
  return h

def Log.hash (log : Log) (link : Link) : IO Hash := do
  match link with
  | .atom a => log.atomHash a
  | .at offset => match ← log.entry offset with
    | .atom a => log.atomHash a
    | .node node => return node.hash

/-! ### Writing -/

def Log.stored (log : Log) (link : Link) : IO Stored := do return ⟨link, ← log.hash link⟩

private def Log.locate (log : Log) (h : Hash) : IO (Option Nat) := do
  if let some offset := (← log.fresh.get)[h]? then return some offset
  let some index := log.index | throw (IO.userError "the database is open for reading only")
  -- Different hashes can share a prefix, so check the whole hash of each suggestion.
  let mut seen : Array UInt64 := #[]
  repeat
    let known := seen
    match ← index.probe (prefixOf h) fun offset => if known.contains offset then none else some offset with
    | .error _ => return none
    | .ok offset =>
      if (← log.hash (.at offset.toNat)) == h then return some offset.toNat
      seen := seen.push offset
  return none

private def Log.append (log : Log) (h : Hash) (record : Nat → ByteArray) : IO Nat := do
  let offset := (← log.tip).length + (← log.pending.get).size
  let bytes := record offset
  log.pending.modify (· ++ bytes)
  log.fresh.modify (·.insert h offset)
  return offset

def Log.putAtom (log : Log) (a : Atom) : IO Stored := do
  let h ← log.atomHash a
  if a.text.utf8ByteSize ≤ maxInline then return ⟨.atom a, h⟩
  if let some offset ← log.locate h then
    unless (← log.atom? (.at offset)) == some a do corrupt "two different values have the same hash"
    return ⟨.at offset, h⟩
  return ⟨.at (← log.append h fun self => (Record.atom a).encode self), h⟩

/-- Store a node once. `older` may suggest a node to fall back to, which never affects the hash. -/
def Log.putNode (log : Log) (edges : List (Stored × Stored)) (older : Option Nat := none) : IO Stored := do
  let (h, links) := nodeOf edges
  if let some offset ← log.locate h then
    if (← log.atom? (.at offset)).isSome || (← log.node offset).edges != links then
      corrupt "two different values have the same hash"
    return ⟨.at offset, h⟩
  let base ← older.mapM log.node
  let offset ← log.append h fun self =>
    let full := (Record.full h links).encode self
    match older, base with
    | some from', some base =>
      if base.depth ≥ maxDepth then full
      else match Fallback.Delta.make? base.edges links with
        | none => full
        | some delta =>
          let short := (Record.fallback h (base.depth + 1) from' delta).encode self
          if short.size < full.size then short else full
    | _, _ => full
  return ⟨.at offset, h⟩

/-- The log, as the code for values and hash trees uses it. Proofs use `Model.store` instead. -/
def Log.store (log : Log) : Store IO where
  fail message := throw (IO.userError message)
  atom? := log.atom?
  node offset := return (← log.node offset).edges
  hash := log.hash
  atomHash := log.atomHash
  putAtom := log.putAtom
  putNode edges older := log.putNode edges older

/-- Discard everything added since the last commit. -/
def Log.rollback (log : Log) : IO Unit := do
  log.pending.set .empty
  log.fresh.set {}
  log.entries.set {}

private def Index.finish (ix : Index) (id : UInt64) (tip : Tip) : IO Unit := do
  -- The slots must reach the disk before the header that says they are complete. Nothing else depends on
  -- when they do, because the index can be rebuilt, so a barrier is enough.
  let file ← ix.file.get
  file.barrier
  let header := putWord (putWord (putWord (putWord .empty indexMagic) id) (← ix.capacity.get).toUInt64)
    (← ix.count.get).toUInt64
  file.write 0 (putHash (putWord header tip.length.toUInt64) tip.hash |>.extract 0 indexHeader)

/-- Make the added nodes permanent, then switch to the new commit. Returning means both are on disk. -/
def Log.publish (log : Log) (commit : Stored) : IO Unit := do
  let some index := log.index | throw (IO.userError "the database is open for reading only")
  let .at offset := commit.link | throw (IO.userError "a commit must be a node")
  let tip ← log.tip
  let pending ← log.pending.get
  let fresh ← log.fresh.get
  log.uncertain.set true
  log.file.write tip.length.toUInt64 pending
  log.file.sync
  let next : Tip := ⟨tip.sequence + 1, tip.length + pending.size, offset, commit.hash⟩
  log.file.write (tipPage next.sequence) (next.encode log.id)
  log.file.sync
  log.tipRef.set next
  log.pending.set .empty
  log.fresh.set {}
  log.blocks.set {}
  for (h, at') in fresh do index.insert h at'
  index.finish log.id next
  log.uncertain.set false

/-! ### Opening -/

private def syncParent (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then (← File.open parent).sync

private def create (path : System.FilePath) : IO Unit := do
  let temporary := path.addExtension "writing"
  let file ← File.open temporary (writable := true)
  file.truncate 0
  let id := getWord (← IO.getRandomBytes 8) 0
  file.write 0 (putWord (putWord .empty logMagic) id)
  let first : Tip := ⟨0, dataStart, 0, 0⟩
  file.write (tipPage 0) (first.encode id)
  file.truncate dataStart.toUInt64
  file.sync
  IO.FS.rename temporary path
  syncParent path

/-- A reader can catch both copies while a writer is changing them, if it is paused between reading them.
So try again for a short time before deciding that they are damaged. -/
private def readTip (file : File) (id : UInt64) (attempts : Nat := 20) : IO Tip := do
  let a := Tip.decode? id (← file.read (tipPage 0) 96)
  let b := Tip.decode? id (← file.read (tipPage 1) 96)
  let tip ← match a, b, attempts with
    | some a, some b, _ => pure (if a.sequence < b.sequence then b else a)
    | some t, none, _ | none, some t, _ => pure t
    | none, none, 0 => corrupt "both copies of the current version are unreadable"
    | none, none, n + 1 =>
      IO.sleep 1
      return ← readTip file id n
  unless dataStart ≤ tip.length && tip.length ≤ (← file.size).toNat && tip.commit < tip.length do
    corrupt "the current version is outside the file"
  return tip

private def openIndex (path : System.FilePath) (id : UInt64) (tip : Tip) : IO (Option Index) := do
  unless ← path.pathExists do return none
  let file ← File.open path (writable := true)
  let header ← file.read 0 indexHeader.toUSize
  unless header.size == indexHeader do return none
  let capacity := (getWord header 16).toNat
  -- The header has room for part of the commit hash, which is enough to tell that the log has changed.
  let expected := (putHash (putWord .empty tip.length.toUInt64) tip.hash).extract 0 32
  unless getWord header 0 == indexMagic && getWord header 8 == id && header.extract 32 64 == expected &&
      capacity > 0 && (← file.size) == slotAt capacity do return none
  return some ⟨path, ← IO.mkRef file, ← IO.mkRef capacity, ← IO.mkRef (getWord header 24).toNat⟩

/-- Visit every committed record. -/
def Log.forRecords (log : Log) (f : Nat → Record → IO Unit) : IO Unit := do
  let stop := (← log.tip).length
  let mut offset := dataStart
  while offset < stop do
    let (record, next) ← log.record offset
    f offset record
    offset := next
  unless offset == stop do corrupt "the last record is too long"

private def rebuildIndex (log : Log) (path : System.FilePath) : IO Index := do
  let temporary := path.addExtension "rebuilding"
  let index ← Index.create temporary 1024
  log.forRecords fun offset record => do
    let h ← match record with
      | .atom a => pure (Merkle.atomHash a)
      | .full h _ | .fallback h .. => pure h
    index.insert h offset
  IO.FS.rename temporary path
  let index := { index with path }
  index.finish log.id (← log.tip)
  syncParent path
  return index

/-- Open a log. Writers must hold the database's exclusive lock. Readers need no lock, because nothing
before the committed length ever changes. -/
def Log.open (path : System.FilePath) (writable := false) (older := false) : IO Log := do
  if writable && !(← path.pathExists) then create path
  let file ← File.open path writable
  let header ← file.read 0 16
  let magic := if header.size == 16 then getWord header 0 else 0
  let format := (magic - magicBase).toNat
  unless magic == logMagic do
    unless magic ≥ magicBase && olderFormats.contains format do corrupt "this is not a Pudding database"
    unless older && !writable do
      throw (IO.userError s!"{path} is in format {format}, and this version uses format {currentFormat}. Run `pudding migrate` to upgrade it.")
  let id := getWord header 8
  let tip ← readTip file id
  let log : Log := ⟨file, id, none, ← IO.mkRef tip, ← IO.mkRef .empty, ← IO.mkRef {}, ← IO.mkRef {},
    ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef false, format⟩
  unless writable do return log
  let indexPath := path.addExtension "index"
  let index ← match ← openIndex indexPath id tip with
    | some index => pure index
    | none => rebuildIndex log indexPath
  return { log with index := some index }

/-- Check every record: its hash, the order of its edges, and that nothing is stored twice. -/
def Log.verify (log : Log) : IO Nat := do
  let seen ← IO.mkRef (∅ : Std.HashSet Hash)
  log.forRecords fun offset record => do
    let h ← match record with
      | .atom a => pure (Merkle.atomHash a)
      | _ =>
        let node ← log.node offset
        let pairs ← node.edges.mapM fun (e, c) => do return (← log.hash e, ← log.hash c)
        unless canonical pairs == pairs && nodeHash pairs == node.hash do corrupt s!"wrong hash at {offset}"
        pure node.hash
    if (← seen.get).contains h then corrupt s!"the node at {offset} is stored twice"
    seen.modify (·.insert h)
  return (← seen.get).size

end PuddingDB.Log
