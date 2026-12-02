# Running the database

From the site directory, run `lake exe pudding-db`. The database listens on
`127.0.0.1:55432`. Set `PUDDING_DB_LISTEN_PORT` to choose another port.
The CMS still runs with `lake exe pudding`. By default it opens the same
files directly. To use the socket, set `PUDDING_DB_PORT` and
`PUDDING_DB_TOKEN_FILE` in the CMS process. An unavailable configured service
causes the operation to fail.

Provision accounts from the site directory with `lake exe pudding user add owner admin`.
Database login and the CMS token endpoint issue the same short-lived bearer
tokens. Put an administrator token in an owner-readable file for a CMS socket
connection. The client reads the file on every request, so callers can replace
an expired token. A remote CMS commit records the identity of that credential.
Readers and editors can query objects in the `public` scope. Only
administrators can check out every scope and submit raw transactions. Revocation and role
changes also apply to the socket. Credentials stay outside commit history.
The socket is intended for local use and has no transport encryption.

## Lean query client

```lean
import PuddingDB.Client

structure Person where
  id : Nat
  name : String
  age : Nat
  deriving PuddingDB.Encode, PuddingDB.Decode

def everyone (conn : PuddingDB.Connection) : IO (Array Person) :=
  conn.find Person

def olderThan (conn : PuddingDB.Connection) (age : Nat) : IO Lean.Json := do
  let db := conn.bindType "people" Person
  db.query "select .name, .age from people where .age > $min order by .id"
    (Lean.Json.mkObj [("min", Lean.toJson age)])
```

Construct a connection with `{ port := 55432, tokenFile := "/path/to/token" }`.
`conn.find Person` is the main way to query. Lean turns the type into a
structural pattern, the server matches every visible object against it, and
the client decodes the results. Patterns are sent with each query and are never
stored.

SQL and Datalog are alternatives that use the same patterns to choose their
rows. Bind each name to a Lean type on the client. For example,
`conn.bindType "List Person" (List Person)` supports
`select * from List Person`. An unbound name is an error. If no visible
object matches, the query returns no rows. SQL and Datalog reject types with
proof fields, because only the application can check proofs. `find` leaves out
objects that fail them.

SELECT supports whole objects, projected field paths, AND comparisons, named
JSON parameters, and one ascending or descending sort key. Use parameters
for strings and structured data. Results contain rows and the commit ID.
Pass `(commit := some id)` to repeat a read at the same revision.
`(mode := .explain)` returns the planned match, filters, sort and projection.
`(mode := .analyze)` executes the plan and adds matched (`scanned`) and returned counts
and elapsed nanoseconds. Field access and comparisons are checked on the
stored values at execution time. Ordered comparisons require two
integers or two strings. The planner matches every visible object.

## Datalog

Type queries, SQL and Datalog all read through one `View`: the objects and
triples in one version that the caller may see. Datalog is a thin client. It
turns each condition into lookups, and never copies stored facts. While a
program runs, it holds only the facts its rules derive, because those are not
in the database.

Pass a `PuddingDB.Datalog.Program` to `conn.datalog`. There are three kinds of
relation:

- **A source** names a bound alias and lists its fields. The field `.` is the
  object itself. Every constructor of the type must have each field, or the
  program is rejected.
- **An edge**, such as `.title($movie, $title)`, follows a field from any
  object. It can also follow a path, such as `.boss.val.name($p, $name)`. It
  does not need a source or a type.
- **A derived relation** is the head of a rule.

A string that begins with one `$`, followed by a name, is a variable. Other
terms are constants, written as JSON values. They can be whole objects. For a
constant string that starts with `$`, double the first one: `"$$x"` means the
string `$x`. With `Edge` bound to a type with fields `.src` and `.dst`, this
program computes reachability:

```json
{
  "sources": [{"relation":"edge","type":"Edge","fields":[".src",".dst"]}],
  "rules": [
    {"head":{"relation":"reach","terms":["$x","$y"]},
     "body":[{"relation":"edge","terms":["$x","$y"]}]},
    {"head":{"relation":"reach","terms":["$x","$z"]},
     "body":[{"relation":"reach","terms":["$x","$y"]},
             {"relation":"edge","terms":["$y","$z"]}]}
  ],
  "output":"reach"
}
```

Here, `edge($x, $y)` becomes three lookups: `$e is Edge`, `find ($e, .src, $x)`
and `find ($e, .dst, $y)`. Explain shows the lookups for each rule.

Rules are positive and range-restricted: every variable in a rule's head must
also appear in its body. The result has no duplicates and no defined order.
Lean proves that the solver's answer is exact, starting from the view's triples
and type matches. The [main README](../README.md#what-is-proved) lists what the
proofs leave out. Analyze also reports the number of steps and the elapsed time.

Administrators and code that calls `Datalog.run` directly have no work limit,
so a program with a very large result can use a lot of time and memory. Other
accounts can use up to 5 million steps, because anyone can register. Going over
that is an error and never returns part of a result. Replies must still fit in
one 16 MiB frame. The server allows 15 seconds each for a request's header and
body to arrive. The Lean client has no time limit when waiting for a reply.

## Wire protocol and commits

Send one UTF-8 JSON request per TCP connection, preceded by its four-byte
unsigned length in network byte order. The reply uses the same framing.
The maximum frame size is 16 MiB, and JSON can be nested up to 1,024 levels.
Available operations include

| Request fields | Result |
| --- | --- |
| `op: "login", login, password` | Bearer token |
| `op: "read", token, commit?` | Checkout with id, parent, submitted base, author, message and the members of each scope (in `changes`). Pointers are read separately |
| `op: "public", token, commit?` | Members of the `public` scope (in `values`) and revision ID |
| `op: "pointer", token, scope, name, commit?` | The pointer's target, or `null`, and the revision ID |
| `op: "commit", token, transaction` | New head ID or a structured rejection |
| `op: "query", token, language, spec, params?, aliases?, mode?, commit?` | Results and revision ID. `language` is `type`, `sql` or `datalog`. For `type`, `spec` is the pattern. |

Values use JSON strings, integers, booleans and arrays. A constructor is an
object such as `{"Person.mk": {"id": 1, "name": "Ann"}}`. `aliases` is a list
of `[name, pattern]` pairs. A pattern has `shapes` and a `refined` flag, which
is true if the type has proof fields.

A transaction supplies a base ID, a message, and a list of
`{scope, add, remove}` changes. Each scope can appear once. `add` and `remove`
are lists of member values, and both are required, even when empty. Only
differences from the base count as edits. Additions merge with concurrent
commits. Removing a member that a concurrent commit has already removed is a
conflict, unless all of your edits to that scope have already been made. A replacement removes the old
value and adds the new one, so competing replacements conflict. A conflict
rejects the whole transaction with `error: "conflict"` and puts the current
head and the conflicting scopes in `detail`. An invalid transaction is always
reported as invalid, even if it also conflicts. The database does not know about
application keys, so it can't detect two additions with the same ID. Set
`strict: true` to require the base to equal HEAD. The CMS uses strict commits because plugins can read many
objects before writing. A no-op returns the current head.

A transaction can also have `moves`, a list of `{scope, name, target}`. The
target is either `{value, layout}`, where `layout` is optional, or `null`,
which deletes the pointer. A move conflicts if someone else has moved that pointer since the
base, unless it already has the same target and layout. Changes and moves are
applied together, or not at all.

Commit IDs are SHA-256 hashes. Before the first commit, the ID is 64 zeros.
That ID always means the empty version. The single linear history is in
`.pudding/store.pudding`. See [Storage](../README.md#storage) for details.

Publishing uses an OS lock and returns only after the commit is on disk. Each
request opens the database again. Queries load every object the caller may see
in that version, whatever the length of the history. To
check for conflicts, a commit loads the members of each scope that it changes.
It also loads the base's members, unless the base has the same stored state.
There are no named branches.

Readers never wait for writers. Each server runs at most 8 commits at once, and
lets at most 64 wait for the database's lock. Any more get `error: "busy"`, and
should try again. A commit whose reply is lost may still have been saved, so
check the history before you send it again.

From the repository root, exercise concurrent clients, restart persistence,
authorization, SQL and recursive Datalog with:

```sh
lake build pudding pudding-db storeTests fileTests
.lake/build/bin/fileTests
.lake/build/bin/storeTests
lake env python3 tests/db_socket.py
lake env python3 tests/db_stress.py
```
