# Pudding

Pudding is a Lean CMS prototype. Its database stores deduplicated values as
triples, and applications supply the types when they query it.
The database lives in `pudding-db/`. The first CMS content type and Markdown
importer live in `core/`. The example content lives in `docs/`.

```lean
import PuddingDB

structure Article where
  title : String
  sections : Array String
  deriving PuddingDB.Encode, PuddingDB.Decode

def example (path : System.FilePath) : IO (Array Article) := do
  let article : Article := ⟨"Welcome", #["Getting started"]⟩
  let db ← IO.ofExcept (PuddingDB.Store.empty.insert article)
  db.save path
  let reopened ← PuddingDB.Store.load path
  IO.ofExcept (reopened.query Article)
```

Values are literals, sequences, or data constructors applied to named
arguments. The database stores no types. At each query, the elaborator turns
the Lean type into a structural pattern. The database matches every object in
the scope against the whole pattern, including nested objects. The application
then decodes the matches. Literals come first, followed by nodes in ID order.

Constructor names are part of a value, so two structures with the same fields
but different constructors stay distinct. Type arguments are not stored. There
is one empty sequence, and it matches every array and list type. Arrays and
lists share one representation.

Derive `Encode` and `Decode` for content types. A type with proof fields needs
handwritten instances, so that decoding checks the proof again. `Title` in the
[movie example](docs/MovieExample.lean) shows how. Integers, natural numbers,
strings and ordinary data types are supported. Floats and indexed types are not.

Each value has one valid form, with argument names in ascending order and no
repeats. Anything else is rejected, never changed. A constructor with ambiguous
argument names is a compile-time error. `insert` also checks that the encoded
value matches its type's structure, and that decoding and encoding it again
gives the same result. An encoder that fails either check causes an error.

An object that fails a type's proof is not a value of that type, so queries
leave it out. If a type has no proof fields, failing to decode a matching
object is an error. The server cannot check Lean proofs, so SQL and Datalog
reject types with proof fields. Use a type query for those.

Inserted values are roots in a named scope, which is `main` by default. Scopes
control ownership and access. They are independent of types. The CMS keeps
pages in `public` and gives each plugin its own scope.

## What is proved

`Matches` in [Correctness.lean](pudding-db/PuddingDB/Correctness.lean) defines
what it means for a value to have the structure described by a schema. Lean
proves these facts:

- `accepts_iff_matches`: the function used by every structural query accepts
  a value exactly when `Matches` holds.
- `empty_matches_every_sequence`: the empty sequence matches every sequence
  type.
- `Fixpoint.solve`: `Derivable` in [Fixpoint.lean](pudding-db/PuddingDB/Fixpoint.lean)
  defines the meaning of a Datalog program. The solver's return type includes
  a proof that a fact is in the result exactly when it is `Derivable`. The
  search does not need to be trusted: every fact is checked before it is
  added, and a final check confirms that none are missing.
- `Reverse.undo_edit`: undoing an edit to a list of roots restores the
  original list, including its order.

The proofs use only Lean's standard axioms. They do not cover how a schema is
computed from a Lean type, the derived or handwritten codecs, hash-consing,
reachability, files or SQL. For Datalog, they do not cover parsing, choosing
source rows, or numbering values and relations for the solver. They also do
not prove that the search finishes. For history, they cover edits to lists of
roots, but not the store, hashing, files or locking. Tests cover parts of these, and
runtime checks cover some of them. `lake test` builds the proofs.

## The file

A `.pudding` file is a UTF-8 snapshot. Its first line is `PUDDING-DB 3`.
Each `T` line is a `[subject, predicate, object]` triple:

```text
PUDDING-DB 3
T [0,null,"First.mk"]
T [0,"name","example"]
T [1,null,"Pair.mk"]
T [1,"left",[0]]
T [1,"right",[0]]
T [2,null,[]]
T [2,0,[1]]
R ["main",[2]]
END 7 1
```

A `null` predicate marks a node's head. Its object is a constructor name, or
`[]` for a sequence. A string predicate is an argument name, and a number is a
sequence position. These are separate kinds of data, so no name is reserved.
Every other object is a string, an integer, or `[id]` for an earlier node.
Nodes are hash-consed: each distinct structure is stored once, however many
objects contain it. Literals are written inside triples. `R` lines record the
roots in each scope. Loading checks the references, ordering, duplicates and
the final counts. Saving drops nodes that no root can reach.

`Store.tripleIndex` builds in-memory SPO, POS and OSP indexes, which cover all
eight combinations of bound positions. They are never saved. Type, SQL and
Datalog queries do not use them yet.

## History

`current.pudding` holds the current state and its commit ID. Loading it never
opens a commit file, so its cost does not depend on the length of the history.
Each commit has its own file in `history/`, which never changes. The file
links to its parent and holds a reverse diff: the removed roots with their old
positions, and the number of added roots. The added roots are always last in
the newer state, so they do not need to be stored again.

An old version is only rebuilt when it is needed, by stepping back one commit
at a time from the current state. This takes longer the further back the
version is. A commit needs older history only if its base is not the current
commit. Commit IDs cover the reverse diff and a hash of the forward change.
Stepping back checks both. Loading the current state does not check it
against its commit.

Values are deduplicated within each file, but not across files. Replacing many
rows therefore stores all of the old rows again in that commit.

Writers supply a base commit. The history layer takes a lock, checks for
conflicts, saves the new commit file, and then atomically replaces
`current.pudding`. A process crash between those steps leaves an unused commit
file. There is no `fsync`, so this does not cover power loss. If
`current.pudding` is missing and there is more than one commit file, loading
fails instead of starting over. The current state must fit in memory.
See the [database service guide](pudding-db/README.md) for socket access,
merge semantics, SQL-style queries, Datalog, and execution plans.

Constructor and argument names are part of the data. Renaming one, or changing
a field's structure, means older values no longer match the new type. They stay
in the database, and the query skips them without an error. There is no
migration system in this prototype. Files in the older
`PUDDING-DB 1` and `PUDDING-DB 2` formats are rejected and left unchanged. So is the older `history.pudding` file.
If one contains only imported pages, move it
aside and run `lake exe pudding import`. Plugin data and pages written directly
to the database are not converted.

## Serve the docs site

From the repository root, run `lake build` and `lake test`. To serve the
example site, use the site directory as your working directory.

```sh
cd docs
lake exe pudding
```

Lake builds the Markdown (MD4Lean) and YAML (L4YAML) parsers into the executable.
Open http://127.0.0.1:8080/ for the site or fetch `/api/site` for its public JSON
response. Without a snapshot the server reads Markdown into memory. A saved snapshot
supplies the site pages once one exists. Run `lake exe pudding import`
after editing source files. The next request sees the new snapshot. Static
files are streamed from `static/`. Set `PUDDING_PORT` to change the port.
Stop the foreground server with Ctrl-C.

| Site path | Purpose |
| --- | --- |
| `index.md.tpl`, `guides/*.md.tpl` | Markdown templates. A page keeps its relative path and gets an `.html` extension. Plain `.md` pages also work. |
| `site.yml` | Optional YAML mapping. Templates interpolate scalar values such as `{{ site.title }}` during import. |
| `static/assets/` | Source media. Files under `static/` are copied into the published site, so `static/assets/photo.jpg` is available as `assets/photo.jpg`. |
| `.pudding/site.pudding` | Optional `PUDDING-DB 3` snapshot used to seed the initial revision. |
| `.pudding/current.pudding` | Current site pages and plugin objects, with the current commit ID. |
| `.pudding/history/` | One file per commit, each with a reverse diff. Back this up together with `current.pudding`. |
| `dist/` | Gitignored generated HTML and static assets. Each successful build replaces this directory, dropping obsolete outputs. |

## Typed HTML and Markdown interchange

A page has an HTML route, a title, and an array of typed blocks. The public
renderer dispatches through `Pudding.ToHtml`. A Lean component can implement
that class and render directly. The built-in page model supports headings,
paragraphs, quotes, lists, code blocks, tables and inline text, emphasis,
links, images, and code.

```lean
import PuddingCore

def hello : Pudding.Page :=
  ⟨"hello.html", "Hello", #[.heading 1 #[.text "Hello"]]⟩

#eval Pudding.toHtml hello
```

| Command (from the site directory) | Operation |
| --- | --- |
| `lake exe pudding` | Start the local site, database-backed JSON API, and HTML frontend. |
| `lake exe pudding api` | Write the public site response to standard output as JSON. |
| `lake exe pudding ui [response.json]` | Render a response from a file or standard input to `dist/`. |
| `lake exe pudding import` | Refresh the database from the site's Markdown files. Deleted sources drop out. DB-authored pages at other routes and values in other scopes are retained. |
| `lake exe pudding render` | Render stored pages to HTML and copy static assets. Works with the Markdown sources and YAML removed. |
| `lake exe pudding export ../exported-docs` | Write page bodies as plain Markdown into a new directory, preserving relative paths. Use a destination outside the site to keep exports out of future imports. |

The backend function `Pudding.API.siteResponse` projects a database snapshot
into a `SiteResponse`. The HTML UI consumes that response. A custom frontend
can fetch `GET /api/site`, or a custom backend can produce the same JSON for
`lake exe pudding ui`. To run both stages offline, run the following command.

```sh
lake exe pudding api | lake exe pudding ui
```

Entities are decoded on import. HTML output links only to relative URLs and to
`http`, `https`, `mailto` and `tel` URLs. Other links and images are rendered
as plain text. The JSON response keeps the original URLs, so custom frontends
must check them.

The export represents expanded content. Markdown spelling, template variables
and YAML configuration are source-level details. On import, the first level-one
heading supplies the page title, followed by the YAML site title or source path.
An independently assigned HTML title is page metadata and has no field in the
plain Markdown export.

## Register a site module

A site composes trusted Lean plugins in its entry point. Each module declares
the capabilities its code uses. The host chooses a mount name and grants the
matching capabilities. The docs executable registers the movie form with the following declaration.

```lean
def registry := Plugins.Registry.empty.register "movies" [.readOwn, .writeOwn] plugin
```

The registry type tracks the names already mounted. Registering a duplicate
or supplying fewer capabilities than a module requires fails during
elaboration. Each registered module gets `/api/plugins/<name>`. Queries
receive a capability-indexed context. The host applies successful actions
as typed additions under the mounted name. It controls HTTP, locking and
disk writes. A separate `readPublicPages` grant provides the public page
projection. Two modules can use identical Lean types without sharing their
stored records, because each module has its own scope.

A module's `objects` are declared in Lean. A query combines those objects
with saved additions to that namespace. Without a file, the persistent layer
is empty. The same module runs against pure in-memory values in tests, and
no build step queries a site database. Saving a movie title appends a movie
revision. The movie query selects the latest revision per movie.

The [movie title example](docs/MovieExample.lean) exposes a filtered picker,
a constructor, or both according to the selected movie. A checked existing
selection is a `Fin options.size` indexing that query. A constructed title
carries a proof that it contains non-whitespace text. Try `/movies.html`
with the docs server running. Run `lake test` inside `docs/` for the module,
HTTP and compile-time rejection tests.

These capabilities govern operations through the Pudding API. Installed Lean
packages and their build scripts are trusted native code. Running third-party
code from an untrusted publisher would require a separate isolation mechanism.
The host authenticates the movie editing action. Read the account setup below
before using Save in the movie form.

## Accounts and authentication

The host uses Lean JOSE for JWTs and Lean bindings to OpenSSL for Argon2id.
Build dependencies include a C compiler, pkg-config and an OpenSSL libcrypto
with the Argon2id provider (OpenSSL 3.2 or later with Argon2 enabled).
Check discovery with `pkg-config --libs libcrypto`.

From the site directory, create the first administrator. The CLI prompts
for a password with terminal echo disabled. A noninteractive caller may
supply one line on stdin.

```sh
lake exe pudding user add owner admin
lake exe pudding user add author editor
lake exe pudding user list
```

Visitors can create a reader account at `/account/register`, then sign in at
`/account`. Logins are case-insensitive. Public registration allows five new
accounts per minute across the local site. The local admin CLI remains
available independently of this limit. Readers can view public content.
Editors and administrators can submit writable plugin actions. Administrators
can also manage accounts. The local CLI trusts the site directory's OS owner.
Use `user password LOGIN`, `user disable LOGIN`, `user enable LOGIN`, or
`user role LOGIN ROLE`. Account changes revoke that user's sessions.

| Endpoint | Purpose |
| --- | --- |
| `POST /api/auth/register` | Accept JSON with `login` and `password`. Return the new reader profile with HTTP 201. Use the token endpoint to sign in. |
| `POST /api/auth/token` | Accept JSON with `login` and `password`. Return a ten-minute bearer token. |
| `GET /api/auth/me` | Return the authenticated user's public account fields. |
| `POST /api/auth/logout` | Revoke the supplied bearer token's session. |
| `GET /api/auth/users` | List account profiles for an administrator. |
| `POST /api/auth/users` | Send JSON with `login` and `op` plus the applicable `role` or `password`. Operations are `add`, `role`, `password`, `disable`, and `enable`. Include `X-Pudding-Action: users`. |

The host checks HS256 signature, token type, issuer, audience, expiry and an
active session. The browser uses a host-only Secure, HttpOnly, SameSite=Strict
cookie on loopback. The existing plugin action header is also required.
Failed logins share a site-wide limit of 20 per minute for the local server.
This version targets the loopback server. A network deployment needs HTTPS
and an explicit trusted-origin policy.

Host accounts live under the owner-only `.pudding/auth/` directory. Each
password uses a random 128-bit salt, Argon2id v1.3, 64 MiB, three iterations,
one lane, and a 256-bit verifier. A separate owner-readable signing key is
generated when the first account is provisioned. Passwords, verifiers, and
sessions are excluded from the content snapshot, Markdown export and plugin
context. Public reads still work on a fresh site before account provisioning.
