import Protobuf
import PuddingDB
import PuddingCore.Outline
import PuddingCore.Text

/-! The editor's protocol. `core/protocol/editor.proto` is the contract for browsers and other languages.
These declarations are the same messages for Lean, and `tests/wire_check.mjs` checks that both agree.

The protobuf notation makes `message`, `oneof`, `enum` and `extend` keywords in every module that imports
this one, so only the editor's endpoints import it. -/

namespace Pudding.Wire
open Protobuf Protobuf.Notation
open scoped Protobuf.Notation

proto_mutual {
  message Value {
    ValueKind kind = 0;
  }
  oneof ValueKind {
    string str = 1;
    string int = 2;
    Items seq = 3;
    Ctor ctor = 4;
  }
  message Items {
    repeated Value items = 1;
  }
  message Ctor {
    string name = 1;
    repeated Field args = 2;
  }
  message Field {
    string name = 1;
    Value value = 2;
  }
}

message Empty {
}

message FieldShape {
  string name = 1;
  uint32 shape = 2;
}

message CtorShape {
  string name = 1;
  repeated FieldShape fields = 2;
}

message Sum {
  repeated CtorShape ctors = 1;
}

oneof ShapeKind {
  Empty any = 1;
  Empty str = 2;
  Empty int = 3;
  Empty nat = 4;
  uint32 seq = 5;
  Sum sum = 6;
}

message Shape {
  ShapeKind kind = 0;
}

message Schema {
  repeated Shape shapes = 1;
  bool refined = 2;
}

message CharId {
  uint64 clock = 1;
  uint64 site = 2;
}

message Insert {
  CharId id = 1;
  CharId after = 2;
  string text = 3;
}

oneof TextEditKind {
  Insert insert = 1;
  CharId delete = 2;
}

message TextEdit {
  TextEditKind kind = 0;
}

message Place {
  string id = 1;
  string parent = 2;
  repeated uint64 rank = 3 [packed = true];
  optional string name = 4;
}

message RowText {
  string row = 1;
  repeated TextEdit edits = 2;
}

oneof ChangeKind {
  Place add = 1;
  Place move = 2;
  string remove = 3;
  RowText text = 4;
}

message Change {
  ChangeKind kind = 0;
}

message Presence {
  uint64 site = 1;
  string user = 2;
  string row = 3;
  uint32 cursor = 4;
}

message Submit {
  uint64 site = 1;
  uint64 seq = 2;
  repeated Change changes = 3;
  Presence presence = 4;
}

message RowState {
  Place place = 1;
  repeated TextEdit text = 2;
  repeated Value blocks = 3;
}

message Welcome {
  uint64 site = 1;
  string version = 2;
  repeated RowState rows = 3;
  Schema blocks = 4;
}

message Applied {
  uint64 site = 1;
  uint64 seq = 2;
  repeated Change changes = 3;
}

message Rendered {
  string row = 1;
  repeated Value blocks = 2;
  string error = 3;
}

message Saved {
  string version = 1;
}

message Problem {
  uint64 seq = 1;
  string reason = 2;
}

message Member {
  string id = 1;
  string login = 2;
  bool approved = 3;
}

message Sharing {
  repeated Member members = 1;
  bool proposed = 2;
  string proposer = 3;
  string news = 4;
  repeated string pages = 5;
  string space = 6;
  string page = 7;
  string root = 8;
  repeated string published = 9;
}

oneof EventKind {
  Welcome welcome = 1;
  Applied applied = 2;
  Rendered rendered = 3;
  Saved saved = 4;
  Presence presence = 5;
  Problem problem = 6;
  Sharing sharing = 7;
}

message Event {
  EventKind kind = 0;
}

message Composed {
  string row = 1;
  repeated Value blocks = 2;
}

/-! ### Converting to and from the messages -/

partial def ofValue : PuddingDB.Value → Value
  | .str s => { kind := some (.str s) }
  | .int n => { kind := some (.int (toString n)) }
  | .seq xs => { kind := some (.seq { items := xs.map ofValue }) }
  | .ctor name args =>
    { kind := some (.ctor { name, args := args.map fun (k, v) => { name := k, value := some (ofValue v) } }) }

private def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some n => if toString n == s then .ok n else .error s!"not a canonical whole number: {s}"
  | none => .error s!"not a whole number: {s}"

/-- Read a value. A browser can send anything, so the server still decodes the result with its type. -/
partial def toValue (v : Value) : Except String PuddingDB.Value :=
  match v.kind with
  | some (.str s) => return .str s
  | some (.int s) => return .int (← parseInt s)
  | some (.seq xs) => return .seq (← xs.items.mapM toValue)
  | some (.ctor c) => return .ctor c.name (← c.args.mapM fun f => do
      let some value := f.value | throw "a constructor argument has no value"
      return (f.name, ← toValue value))
  | none => throw "a value has no kind"

def ofSchema (s : PuddingDB.Schema) : Schema where
  refined := s.refined
  shapes := s.shapes.map fun
    | .any => { kind := some (.any {}) }
    | .str => { kind := some (.str {}) }
    | .int => { kind := some (.int {}) }
    | .nat => { kind := some (.nat {}) }
    | .seq i => { kind := some (.seq i.toUInt32) }
    | .sum ctors => { kind := some (.sum { ctors := ctors.map fun (name, fields) =>
        { name, fields := fields.map fun (f, i) => { name := f, shape := i.toUInt32 } } }) }

def ofId (id : Text.Id) : CharId := { clock := id.clock.toUInt64, site := id.site.toUInt64 }
def toId (id : CharId) : Text.Id := ⟨id.clock.toNat, id.site.toNat⟩

/-- Character edits, with each run of typed text sent as one insert. -/
def ofEdits (edits : List Text.Edit) : Array TextEdit := Id.run do
  let mut out : Array TextEdit := #[]
  let mut run : Option (Text.Id × Option Text.Id × String × Text.Id) := none
  for e in edits do
    match e, run with
    | .insert id (some prev) c, some (first, after, text, last) =>
      if prev == last && id.site == last.site && id.clock == last.clock + 1 then
        run := some (first, after, text.push c, id)
        continue
      out := out.push (flush first after text)
      run := some (id, some prev, String.singleton c, id)
    | .insert id after c, some (first, after', text, _) =>
      out := out.push (flush first after' text)
      run := some (id, after, String.singleton c, id)
    | .insert id after c, none => run := some (id, after, String.singleton c, id)
    | .delete id, _ =>
      if let some (first, after, text, _) := run then out := out.push (flush first after text)
      run := none
      out := out.push { kind := some (.delete (ofId id)) }
  if let some (first, after, text, _) := run then out := out.push (flush first after text)
  return out
where
  flush (first : Text.Id) (after : Option Text.Id) (text : String) : TextEdit :=
    { kind := some (.insert { id := some (ofId first), after := after.map ofId, text }) }

def toEdits (edits : Array TextEdit) : Except String (List Text.Edit) := do
  let mut out : Array Text.Edit := #[]
  for e in edits do
    match e.kind with
    | some (.delete id) => out := out.push (.delete (toId id))
    | some (.insert i) =>
      let some first := i.id | throw "typed text has no id"
      let first := toId first
      let mut after := i.after.map toId
      for (c, n) in i.text.toList.zipIdx do
        let id : Text.Id := ⟨first.clock + n, first.site⟩
        out := out.push (.insert id after c)
        after := some id
    | none => throw "an edit has no kind"
  return out.toList

def ofPlace (id : String) (row : Outline.Row) : Place :=
  { id, parent := row.parent, rank := row.rank.toArray.map (·.toUInt64), name := row.name }

/-- A message with its length in front, so that many can follow each other in one response. -/
def frame [ProtoMessage α] (msg : α) : Except String ByteArray := do
  let body ← (Protobuf.encode msg).mapError toString
  let mut head := ByteArray.empty
  let mut n := body.size
  repeat
    if n < 128 then
      head := head.push n.toUInt8
      break
    head := head.push ((n % 128) + 128).toUInt8
    n := n / 128
  return head ++ body

/-- Split a response into its messages. -/
def unframe [ProtoMessage α] (bytes : ByteArray) : Except String (Array α) := do
  let mut out := #[]
  let mut i := 0
  while i < bytes.size do
    let mut n := 0
    let mut shift := 1
    repeat
      let some b := bytes[i]? | throw "a message was cut short"
      i := i + 1
      n := n + (b.toNat % 128) * shift
      shift := shift * 128
      if b < 128 then break
    if i + n > bytes.size then throw "a message was cut short"
    out := out.push (← (Protobuf.decode (bytes.extract i (i + n))).mapError toString)
    i := i + n
  return out

end Pudding.Wire
