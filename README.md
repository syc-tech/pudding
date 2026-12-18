# Pudding

Pudding is a Lean CMS prototype. Its database stores deduplicated values as
triples, and applications supply the types when they query it.
The database lives in `pudding-db/`. The first CMS content type and Markdown
importer live in `core/`. The example content lives in `docs/`.
[Pudding Cups](pudding-cups/README.md), a peer-to-peer workspace for sharing Lean
proofs, notes and files, lives in `pudding-cups/`.
[Cateye](cateye/README.md), which draws a Lean project's types and functions as a
diagram, lives in `cateye/`. Editors can open it in a site at `/cateye`.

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
then decodes the matches. Results have no defined order.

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

## Storage

A site's data is in `.pudding/store.pudding`. Everything is stored as triples:

```text
(parent hash, edge hash, child hash)
```

A parent's hash covers its sorted `(edge, child)` pairs, so the order of its
edges does not matter. An object's constructor is one of its edges. Array
positions are edges too, so arrays keep their order. Each distinct node is
stored once, whichever version or scope uses it. Very short text and numbers
are written inside the triples that use them, but their hashes are the same.

**Versions.** A commit links to a state, to the previous commit, and to the
commit its author started from. A state links each scope to its members and its
pointers, which are both kept in hash trees. A tree's shape depends only on its
contents, so equal states have the same hash, however they were reached. A
change adds new nodes only along the paths that changed. Each version has its
own root, so its state is read directly. Finding an old commit follows one link
for each commit in between. Members of a scope have no order, and are placed by
their hash. Pointers are placed by their names, so they are in name order, and
the pointers whose names share a prefix, such as `row/` or `files/docs/`, are
read without reading the others. A pointer name has at most 256 bytes of UTF-8
and no zero byte. A tree has no node for a digit that all of its keys share, so
a long common prefix does not add a chain of nodes that every change rewrites.

**Pointers.** Objects never change. A named pointer can be moved to another
object, in the same transaction as any other change. A pointer can also have a
layout, for things that are not part of the object's identity, such as order,
whitespace and comments. Files with different formatting can share one object
while each keeps its own layout. The Markdown importer does not save layouts
yet. Queries include pointer targets, but not layouts.

**Fallback.** On disk, a changed node can be stored as its differences from an
older node, which is used for everything else. Hashes always cover all of a
node's edges, so this never affects identity. After 16 fallbacks in a row, the
next version is stored in full. The differences are used only if they rebuild
the node exactly and take less space.

**The file.** New data is only ever added to the end. A link is a distance back
in the file, so a reader can jump straight to what it needs. The only record
that changes is the current version. It has two copies, each with a checksum,
which are updated in turn. A commit forces its data to disk before it updates
this record, and then forces the record to disk too. A commit that fails while
this is happening makes the writer stop until the database is reopened. Readers
need no lock, and keep the version they opened. Writers use a lock.

`store.pudding.index` helps writers find existing hashes. It only makes
suggestions, and the stored contents are always compared. If it is missing or
does not match the main file, the next write rebuilds it by reading the whole
main file. Doubling its size also takes longer than a normal commit. You only
need to back up `store.pudding`.

The engine is written in Lean. `native/file.c` contains the only C code in the
database itself. It opens files, reads and writes at a position, gets or
changes a file's size, forces data to disk, and keeps writes in order. Only the
index relies on write order alone, because it can be rebuilt. The data and the
current version are always forced to disk.

Reading checks a record's format, but does not calculate every hash again.
`Log.verify` checks the whole file: every hash, the order of every node's
edges, and that nothing is stored twice.

### Older databases

The log is in format 6. `lake exe pudding migrate` upgrades a log in format 4
or 5. Those formats store values, commits and the leaves of trees as format 6
does, and differ only in how trees are split, so the upgrade reads every
version without knowing the older layout. It checks every hash of the original,
writes each version into a new log, then reads every version back and compares
it with the original. Only then does the new file replace the old one, and the
original is kept as `store.pudding.formatN`. Commit IDs stay the same, because
they depend only on what each version holds.

Any change to how something is stored needs a new format number, an upgrade
from the one before, and a fixture: `tests/fixtures/formats/formatN.pudding`
holds the same history (`tests/FormatHistory.lean`), written by the program of
each format with `lake exe formatFixture`. `lake exe upgradeTests` checks that
each older fixture upgrades to exactly the commits that the current program
writes for that history, and that the current fixture still opens.

Run `lake exe pudding migrate` to convert a version 3 database. It compares
every version with the original before putting the new file in place, and does
not change the old files. Commit IDs do change. Until an older database has
been converted or moved aside, Pudding reports an error, so it is never treated
as empty. Versions 1 and 2, and the older `history.pudding` file, cannot be
converted. Move them aside, then run `lake exe pudding import` to rebuild pages
from Markdown. This does not restore plugin data or pages that were written
directly to the database.

Constructor and argument names are part of the data. After one is renamed, or a
field's structure changes, older values no longer match the new type. Queries
leave them out without an error. There are no migrations for application types.

In-memory stores can still be saved as readable `PUDDING-DB 3` snapshots, which
also list one triple per line:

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

## What is proved

Lean proves these facts, using only its standard axioms:

| Theorem | What it says |
| --- | --- |
| `accepts_iff_matches` | Structural matching accepts a value exactly when `Matches` holds. |
| `empty_matches_every_sequence` | The empty sequence matches every sequence type. |
| `Merkle.nodeHash_perm` | The order of a node's edges cannot change its hash. |
| `Delta.make?_exact` | Stored differences always rebuild exactly the node they stand for. |
| `Model.meets_putValue` | Storing a value gives its own hash, which depends only on the value, and a link that holds it. |
| `Model.getValue_putValue` | Reading a stored canonical value always succeeds and gives exactly that value, whatever is stored later. |
| `Tree.meets_build`, `Tree.meets_update` | Building or updating a hash tree gives the one correct tree for its contents. |
| `Tree.Holds.hash`, `Tree.rootHash_perm` | A tree's hash depends only on its contents, not on their order or on earlier changes. |
| `Tree.reads_find?`, `Tree.reads_entries` | Finding a key and listing a tree always succeed. They give the right entries. |
| `Record.decode_encode` | Decoding an encoded record gives it back exactly, whatever bytes are around it. |
| `Lens.comp`, `Format.lens`, `Lens.checked` | Composed lenses, file formats and rule translations all keep the three lens laws: writing back an unchanged view changes nothing, what is written is read back, and a new source reads back as its view. |
| `Format.checked` | A format built from any parser and printer prints every file back byte for byte, and prints only trees that read back exactly. |
| `Text.text_eq` | People editing one row at once see the same text once they have the same edits, whatever order the edits arrived in. |
| `Rank.between_some`, `Rank.between_none` | A new row's position always fits strictly between its neighbours, and leaves room before it. |
| `Record.decode_part` | Decoding only the start of a record either fails, so the log reads more, or gives the right record. |
| `Repo.commit_exact` | If a commit succeeds, its state is exactly the old one with the requested changes (`State.after`), and every change was allowed (`State.Allows`). Reading the commit gives exactly its details. The version it started from still means the same. All of this holds whatever is stored later. |
| `Repo.reads_members`, `reads_hasMember`, `reads_pointer`, `reads_pointers`, `reads_objects` | Reading a version always succeeds. It gives exactly its members, pointers, layouts and objects. |
| `Repo.reads_pointersUnder`, `Tree.reads_under`, `NameKey.prefixed_key` | Listing the pointers under a prefix gives exactly those whose names start with it, each once, and reads only the subtree that holds them. |
| `Repo.HoldsState.same_hash` | Versions with the same members and pointers have the same state hash, in any database and after any changes. |
| `Value.eq_of_beq` and the `LawfulBEq Value` instance | `==` is true exactly when two values are equal. |
| `Repo.reads_plan` | Planning a commit always gives an answer. It reports a conflict exactly when `State.Conflict` holds, and an invalid proposal exactly when it is not `Valid`. Otherwise, the edits left to make give exactly `State.merge`, and are all allowed. |
| `Repo.publish_exact` | If planning finds no problem and the commit succeeds, the new version is exactly the merge. |
| `Repo.merge_one_move` | A commit that moves one pointer changes only that pointer, and is refused exactly when someone else has moved it elsewhere since the commit's base. |
| `Site.pagesOf_nodup`, `Site.moves_exact` | The site has at most one page at each address. Committing an edited snapshot of the site gives exactly its pages, and two pages at one address are refused. |
| `loadState_exact`, `loadState_clash` | Loading a view gives exactly the objects and triples that can be reached from the visible scopes. It fails only if two different visible values have the same hash, and then it always fails. |
| `View.mem_select` | A type query over an exact view returns exactly the visible values that match. |
| `Stored.holds_exact` | With an exact view, Datalog starts from exactly the visible triples and type matches. |
| `Graph.mem_ofList` | Building a graph neither loses nor adds triples. |
| `Graph.mem_find` | A lookup returns exactly the triples that fit its pattern. |
| `Stored.mem_lookup` | Each question the solver asks returns exactly the stored facts that fit. |
| `Fixpoint.solve` | The stored facts and the result together contain exactly the facts that are `Derivable`. This is part of the solver's return type. |

The Datalog search does not need to be trusted. Each fact is checked before it
is added, and a final check confirms that none are missing.

A merge is defined in `Merge.lean` by comparing three versions: the one an
author started from (`base`), that version with their edits (`mine`), and the
current one (`now`). Wherever `mine` is the same as `base`, the merge keeps
`now`. Everywhere else, it uses `mine`.

The code for values, hash trees, versions, commits, merges and loading views is
written once, over a small set of operations in `Store.lean`. The database runs it on the log, and the theorems
run the same code on `Model.lean`, a pure model of the log. They hold for any
record sizes and any suggestions from the index. The theorems about reading
start from a value, tree or version that was stored correctly. The theorems about
writing say what is true *if* a write succeeds. A write can fail, for example
if two different nodes have the same hash.

The log uses `IO`, which Lean cannot reason about, so it is **not proved that
the log behaves like the model**. The storage tests run the same tree edits on
both and compare the results. They also check that the model does not always
fail, and compare one value's hash with a result computed separately in Python.

These parts are tested, but not proved:

- that the log behaves like the model, including its file access, caches,
  index, use of fallbacks and crash recovery
- our SHA-256, which is compared with published results and a separate
  implementation. It is sealed, so proofs cannot depend on how it works
- the steps around planning and making a commit: locking, finding the base
  version, opening the log, and making the new commit the current version
- finding an older version, and building the reply when a client reads one
- deciding which scopes a caller may see
- turning Lean types into patterns, and encoding and decoding values
- turning Datalog into lookups, and SQL
- whether the Datalog search always finishes

The proofs about storing, reading and merging never assume that different
things have different hashes. Loading a view fails if two different visible
values have the same hash, so neither is left out without an error. When a commit removes a value, or moves or deletes a pointer,
it also checks that it found the right object or name, not only one with the
same hash. If two hashes were ever equal, the commit would fail instead of
changing the wrong thing. Tests check this by pretending that some hashes are
equal.

Equal values have equal hashes. The reverse cannot be proved, because it
assumes that SHA-256 has no collisions. Writes compare the contents whenever a
hash already exists, so a collision between stored nodes is an error. Datalog
compares hashes. Objects in a view cannot share one, but the proofs do not rule
out a constructor or edge name having the same hash as something else. We also have to trust the C code, Lean's compiler and runtime,
and the operating system. `lake test` builds all the proofs.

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
| `.pudding/store.pudding` | Every version of the site's pages, plugin objects and pointers. Back this up. |
| `.pudding/store.pudding.index` | Helps writers find stored values. It is rebuilt if needed. |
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
| `lake exe pudding socket [open \| close]` | Show, or let people other than administrators use the database socket, or stop them. |
| `lake exe pudding migrate` | Upgrade a format 4 or 5 database, or convert a version 3 one, checking every version first. Also move accounts from `accounts.json` into their own database. |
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

## Outlines

The editor (in progress) stores a document as an outline of rows. Each row is
Markdown, kept under its own pointer, so edits to different rows merge. Rows
also allow:

| Syntax | Meaning |
| --- | --- |
| `$x^2$`, `$$x^2$$` | LaTeX, typeset in the browser. |
| `[[name]]` | The child row with this name goes here. On its own line it can be any blocks. In a line of text it must be paragraphs, or it is listed below the row instead. |
| ` ```penrose ` | A Penrose diagram's substance. Add `variation=Word` to keep the same layout. |
| ` ```latex-macros `, ` ```penrose-domain `, ` ```penrose-style ` | Definitions for this row and every row below it. |

`Outline.Rows.compose` puts each named child where its name appears and lists
the other children after the row, in order. A row cannot contain itself, and a
name with no child stays visible as `[[name]]`. Pages imported from Markdown
files do not use these extensions, so a dollar sign there is still text.

The editor talks to the server with protocol buffers. `core/protocol/editor.proto`
is the contract, and `PuddingCore.Wire` declares the same messages for Lean.
Content travels as database values, and the browser receives each type's
structure, so a new kind of block does not change the protocol. The server
decodes everything it receives with the Lean type. `lake exe wireTests` checks
that protobuf.js reads the server's messages as the contract says. It needs
Node and `npm install` in `tests/wire`.

## Translations

The server translates between shapes of objects, so an application does not
import other formats. A `Rule` is a source pattern and a view pattern over the
same variables. It is data, so applications can register rules at run time.
This rule reads Markdown task items as `Todo` values:

```text
Item.mk{blocks: [paragraph{body: [text{value: ?1}]}], checked: some{val: ?0}}
  ⇅
Todo.mk{done: ?0, title: ?1}
```

Writing a `Todo` back changes only the parts its variables cover. Every write
is checked to read back exactly as written, and a write that would not is
refused. The three lens laws are proved for every rule. That a write to a
well-formed rule always succeeds is tested, not yet proved.

The server keeps rules in the `rules` scope, one pointer per rule. Type, SQL
and Datalog queries see the visible objects and what the rules read from them,
so a Lean application can query `Todo` while the todos live in Markdown files.
A type query with `"origins": true` also says where each translated object was
read from. The `put` operation writes a changed object back there: the rest of
the pointer's target and its layout stay as they were, so the next
`files sync` changes one line of the file. Translated objects are not
translated again, and rules do not yet say where new objects should go.

## Files as objects

`MarkdownFormat.format` reads a Markdown file as blocks, which the database
stores and queries, and a layout, which holds only the spelling the blocks do
not record: which emphasis marker was used, how a list was indented, where an
escape was written. In this README, 247 of 24,870 characters are layout.
Printing the blocks with their layout gives the file back byte for byte.
Printing changed blocks with the old layout keeps the spelling of everything
that did not change.

The parser is written in Lean. It follows CommonMark and GitHub's extensions,
plus `$math$`, `[[name]]` and the outline's fenced blocks. Both format laws are
checked, so they hold whatever the parser does: a block it cannot print back
exactly is kept as a raw block. `lake exe formatTests` checks that the
repository's Markdown files and a set of harder samples parse with no raw
blocks, give the same blocks as md4c, and survive an edit to each block with
every other line unchanged. Reference links (`[a][x]` with `[x]: url`
elsewhere) are not supported yet, so their definitions are kept raw.

`YamlFormat.format` reads YAML the same way. A mapping is a constructor named
`Yaml.map` whose arguments are its keys, so a rule can match it to a Lean
structure; key order, comments, indentation and quoting are layout. It reads
block mappings and sequences, plain and quoted scalars, one-line flow
collections and `|` literal blocks. Anchors, tags, folded and multi-line
scalars and multiple documents are kept raw for now. `lake exe yamlTests
--files LIST` checks real files: of 44 configuration files in this project's
dependencies, all print back exactly and 42 are read fully, and 2,175 edits
to their strings each changed exactly one line. Given a copy of the
[YAML test suite](https://github.com/yaml/yaml-test-suite) (its `data`
branch), `lake exe yamlTests DIR` checks that every input prints back exactly
and that every input read fully matches the suite's expected JSON.

`LeanFormat` reads Lean files with Lean's own parser and the file's imports.
A syntax node is a constructor named by its kind, such as
`Lean.Parser.Command.theorem`, so queries can find declarations, and the layout
is the whitespace and comments around each token. Only commands that change
what later commands can parse, such as `open` and `notation`, are elaborated.
Parsing needs the imports, which is IO, so Lean cannot prove the format laws
here; the same checks run when files are read and written instead. Each file
is read by `pudding-lean` in a process of its own, because loaded imports are
only freed when a process ends. Of this project's 75 Lean files, 73 are read as
trees (the other two belong to the `docs` project), taking about 0.9 seconds
each, and renaming a name was written back in 72 of them. `lake exe leanTests
[FILES]` runs this check.

`LatexFormat` reads LaTeX the way TeX does: text where a run of spaces is one
space and `\%` is the character, `Latex.par` for a blank line, commands with
the `[…]` and `{…}` arguments that follow them, `\begin…\end` environments,
math and groups. Comments, the spaces TeX skips after a command word, line
wrapping and the choice of math delimiters are layout, and `verbatim`-like
bodies are kept as text. Three LaTeX files found on this machine are read
fully, and every edit to their text printed back exactly and changed at most
one line. An edit that TeX could not express, such as two spaces in a row, is
refused. `lake exe latexTests [FILES]` runs these checks.

`lake exe pudding files sync [DIR]` keeps a directory and the database in
step, like a Git working copy. Each text file is a pointer in the `files`
scope, named by its path. Markdown, HTML, YAML, Lean and LaTeX files are stored as their
trees with their layout, and other text files as one string. A file that
prints the same as its stored version is not parsed again. A sync commits the files changed
on disk since the last sync, merged with changes made in the database
meanwhile, then writes the database's changes to disk. A file changed in both
places is a conflict, and neither copy is overwritten. Hidden files, `dist`,
`node_modules` and files that are not UTF-8 are left out.

### HTML files

Files ending in `.html` or `.htm` use `Pudding.HtmlFormat.format`. A
`Pudding.HtmlFormat.Document` contains an array of nodes for elements, text,
comments and doctypes. Elements have a name, ordered attributes and children.
A missing attribute value denotes a boolean attribute. The source layout keeps
spacing, quotes, tag spelling and entity spellings. Scripts and styles are
data. Parsing never runs them.

Query a file pointer by decoding its value as a `Document`, or use
`Rule.occurrences` on `Pudding.HtmlFormat.Node.element` to find nested elements.
[BlogTests](tests/BlogTests.lean) shows both queries and a database edit that
changes an attribute and text on disk. Run `lake exe blogTests [FILES...]` to
check additional HTML files for structured parsing and exact round trips.

This is a source parser. It does not implement browser error recovery or
insert implied DOM nodes. Unsupported markup is retained as `Html.raw` if
the tree cannot be reproduced exactly. The checked printer refuses edits
that would parse as a different tree. File sync does not publish HTML as
public site routes.

## Static blogs and ejected objects

`PuddingDB.Ejected α` maps an existing file to one typed object with a parser
and a printer. An in-memory snapshot combines these entries with an optional
base store. Query again with the original base to see external changes.
A write uses the entry’s path, verifies the new value by parsing the proposed
text, and replaces the file. These are local, single-file operations with no
history, socket, concurrent transaction protocol or persistent copy.

```lean
import PuddingCore.Blog

open Pudding

def published (dir : System.FilePath) : IO (Array Blog.Post) := do
  return (← Blog.query dir).filter (fun p => !p.draft)

def retitle (path : System.FilePath) (title : String) : IO Unit :=
  (Blog.entry path "my-post").update fun p => .ok { p with title }
```

The blog reader discovers `slug.md` and `slug/index.md` and queries the
`posts` scope. It reads YAML title, date, summary, image and draft fields.
Use a boolean for draft. A missing draft flag means published. Unknown
front matter stays in the file. The renderer accepts Markdown, math and
a [limited set of HTML tags](core/PuddingCore/Render.lean) including
`details`, `summary`, `mark`, `sub`, `sup` and `kbd`. Other HTML is escaped.
Use Markdown links and images for URLs.

```sh
lake build pudding-blog
.lake/build/bin/pudding-blog ../dmn-gh/src/posts/md
.lake/build/bin/pudding-blog ../scl-gh/src/posts/md --drafts
```

For headless use, add `--api` for a standard `API.SiteResponse` with typed
blocks. The default JSON also carries blog metadata and rendered post HTML.
Both paths query the same posts and compose the same blocks.

In either blog, `npm run build` invokes [the build adapter](static-blog/build.mjs)
and [Pudding’s static layout renderer](core/PuddingCore/BlogSite.lean).
The renderer uses trusted HTML templates in `site/` and escapes metadata.
Only rendered body fragments and site templates supply markup. The adapter
typesets math, highlights code, copies media, and adds the Pudding chart
and Penrose scripts where needed. Output is a static `_site/` directory.

### Local CMS and static builds

Build the CLI and add the checkout’s binaries to the current shell.

```sh
lake build pudding pudding-blog
export PATH="$PWD/.lake/build/bin:$PATH"
cd ../dmn-gh  # or ../scl-gh
npm ci
pudding dev
```

Open the printed Pudding CMS address. The second address is the dev site.
Both listen on loopback. Set `PUDDING_PORT` to choose the editor port.
Run only in trusted projects. These commands invoke project npm scripts.
The blog editor runs locally without the notebook service or a user account.

The editor previews the article body while you type. Save with Cmd/Ctrl+S
to rebuild the complete site, including drafts, under `_preview/`. Use
**Saved page** to see the layout, typesetting and scripts. A stale save is
rejected. Copy your changes before reloading if the source changed externally.

New posts default to Markdown and draft status. Choose **Pudding DB** on
creation to commit a typed post to the `posts` scope of
`src/posts/md/posts.pudding`. The editor preserves each existing post’s
storage and slug. Both storage types share one set of routes. The DB
is optional. Its index is disposable. Use one editor process per project.
CI needs access to the same source data. A database includes history and
drafts, so only check it into a public repository if all of it can be public.

Run `pudding build` to materialize the published site under `_site/`.
Unlike an ejected Markdown object, this derived output is one-way.
It includes rendered Cup references, local media, templates and bundled
assets. No editor or DB is deployed. External resources such as comments
and remote images still depend on their hosts. Editing output is temporary.

Run `node --test static-blog/test-dev.mjs` in Pudding for the CMS tests.

### Sharing a Cup excerpt

Publish the excerpt in a Markdown module with the Cup members’ approvals.
From the publisher’s Cups workspace, export that module to the publisher’s
public assets. Use the stable module ID, not an individual edit’s ID.

```sh
python3 /path/to/pudding/pudding-cups/blog_publish.py CUP_ID MODULE_ID /path/to/dmn-gh/public/cups
```

The command writes only `CUP_ID/MODULE_ID.md` under the export directory.
Rerun it and redeploy the publisher after edits or withdrawals. Pending
changes stay private. Concurrent published branches require a merge.
Withdrawing the latest publication removes the export without restoring
an older copy. Public text may remain in previously published artifacts.

Paste the printed fenced `cup` block between paragraphs of the receiving
post. This stable reference is all the consumer stores. For example, in SCL:

```sh
PUDDING_CUP_SOURCE=../dmn-gh/public/cups npm run build
PUDDING_CUP_SOURCE=../dmn-gh/public/cups npm run --silent api
```

For Pages, set the receiving repository’s Actions variable
`PUDDING_CUP_SOURCE` to the trusted publisher’s HTTPS directory ending
in `/cups`. All references in a build share that source. The publisher
controls the bytes served. The consumer does not verify Cup signatures
or need a replica, keys or membership. Both renderers read each referenced
module once per build and insert a block quote. The excerpt cannot include
other files. Relative links resolve on the receiving site. A missing export
fails the build. Existing static pages keep their content until redeployed.

During development the consumer watches a local export directory.
For GitHub Pages, DMN can trigger SCL’s existing `workflow_dispatch` after
each successful deployment. Set DMN’s `SCL_REBUILD_TOKEN` Actions secret
to a token scoped to the SCL repository with Actions write permission.
The dispatch carries no Cup data. Without that secret the step logs a
notice and skips delivery. A withdrawn dependency fails the consumer build.
Remove or replace its reference and redeploy to remove previously served text.

With both blogs beside Pudding, run `lake build pudding-blog pudding-cups`
and `python3 pudding-cups/tests/blog.py`. Temporary signed replicas publish
a paragraph from DMN’s headless feed. The test checks approval, refresh,
withdrawal and unchanged SCL source, leaving a local preview at
`../scl-gh/_cup-preview/example.html`.

## Editing notebooks together

`lake exe pudding` serves an outline editor at `/editor/NOTEBOOK` to signed-in
users. Each row is Markdown with `$math$`, `[[name]]` for a named child row and
` ```penrose ` diagrams, edited in place like a document. Enter adds a row,
except inside a fenced code block that is still open, where it adds a line, Tab
and Shift+Tab indent and outdent, ↑ and ↓ move between rows, and typing `/` in
an empty row lists the kinds of block, taken from the schema the server sends.
Drag a row by its bullet to move it before, after or inside another. Clicking a
bullet, or ⌥→, zooms into that row, which becomes the page's title;
breadcrumbs and ⌥← lead back up, and the address keeps your place, so Back
works. Hovering a row shows **name**, to name it for `[[name]]`. **Preview**
shows the row you are in with its named rows in place. `/editor` lists the
notebooks.

**Datasets and charts.** A ` ```dataset name=sales ` block holds CSV whose first
row names the columns. It is stored as a structured dataset and shown as a
table that folds away. A ` ```chart ` block with `type: bar` (or `line`,
`scatter`), `data: sales`, `x: month`, `y: revenue` and an optional `title`
draws that dataset, in the editor and on published pages, with
`core/editor/charts.js`.

**Sharing publicly needs everyone.** Whoever edits a notebook is one of its
members. Any member can propose sharing it, the whole notebook or the row they
are in, as a named page; it is published only when every member has approved,
and anyone declining ends the proposal. Approvals are for the content as it
was, so an edit before everyone agrees asks everyone to approve again.

**Namespaces.** A page goes at `/USER/PAGE`, `/GROUP/PAGE`, or `/PAGE` in the
site's own namespace, which only administrators can publish to; `/USER` and
`/GROUP` list their pages. Users and groups share one set of names, and paths
of the site itself, such as `account`, `api` and `editor`, are reserved. Anyone
can create a group on their account page, and its members can publish to it.
Nobody manages a group, and its members change only by agreement, proposed
like a pull request. Someone joins when every member and they have approved;
anyone may ask to join, and a member who arrives while a proposal is open is
asked too. Nobody is removed: members who want to go on without someone propose
a fork under a new name, which takes effect when everyone in the fork has
approved, and the group itself, with its name and pages, stays as it was. So
one member cannot take a group from the rest. One decline closes a proposal,
anyone may leave, and administrators have no say over a group they are not in.
Each page is a pointer
named by its address, so there is never more than one page at an address. If two
people publish or take down a page at the same address at the same moment, the
second is refused and asked to look again. Published pages have
their own stylesheet, and work without a network. Math is typeset with KaTeX and diagrams are drawn with Penrose.
Both are built into the program, with KaTeX's fonts, so neither the editor nor
published pages load anything from another site, and `pudding render` copies
them next to the pages. Their addresses carry a version, so browsers keep them
until they change. `core/editor/vendor` holds these copies and their licenses;
`penrose.js` is `@penrose/core` 3.0.0 bundled with esbuild, with
`PACKAGE_VERSION` defined for MathJax.

Several people can edit at once, even within one row. The browser streams
events from `GET /api/editor/NOTEBOOK/events` and sends changes to
`POST /api/editor/NOTEBOOK/submit`, as protocol buffers. The server holds each
open notebook in a room, applies changes in the order it receives them, and
saves changed rows together after a pause of a second, or at least every five
seconds. Each row is a pointer `row/ID` in the scope `notes/NOTEBOOK`, whose
layout keeps its exact Markdown. Readers can watch; editors can change.

`core/editor/text.js` is the browser's copy of the character merging, and
`lake exe roomTests` checks that it gives the same text as the Lean version.
`node tests/editor_http.mjs .lake/build/bin/pudding` runs two browsers against
a real server.

To serve other machines, set `PUDDING_HOST=0.0.0.0`, and list the names the
server is reached by in `PUDDING_HOSTS`, such as `notes.example.com`. Browsers
only send the sign-in cookie over HTTPS, so pages served by Pudding itself need
an HTTPS proxy (then set `PUDDING_ORIGIN=https://notes.example.com`). An
application served from somewhere else can instead sign in with
`POST /api/auth/token`, which returns a JWT valid for ten minutes, send it as
`Authorization: Bearer …`, and renew it with `POST /api/auth/refresh`. List its
origin in `PUDDING_CORS_ORIGINS` so browsers let it call the API. The editor
page can run elsewhere too: give its `<body>` a `data-api` address and put the
token in `sessionStorage` as `puddingToken`. Over plain HTTP anyone on the
network can read a token, so use HTTPS beyond a trusted network.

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

The accounts are a database of their own, `accounts.pudding`, apart from the
site's. It holds the users by login, the groups by name, the sessions and the
limits on sign-ins, each as a pointer, so a login or a group name can exist
only once. Every change is a commit whose author and message say what
happened, such as `bo signed in`, `A sign-in as bo failed` or
`bo added ada to club`, so the history is a record of who did what. It keeps
no secrets: a session is kept as the SHA-256 hash of its ID, and the password
verifiers and private keys are in `verifiers.json`, which is overwritten when
one changes and so keeps no old ones.

Each account has a signing key: an Ed25519 key, made with the account, or at
its next sign-in for an account from before there were keys. The accounts'
database has the public half, and `lake exe pudding user key LOGIN` prints it
with the key's ID, which is the SHA-256 hash of the public text. A signature
is an OpenSSH signature in a namespace that says what it is for, the same that
`ssh-keygen -Y sign` makes, and only its one written form is accepted
(`Signing.accepted_eq_written`). [Pudding Cups](pudding-cups/README.md) signs
with the same code. The rest of Pudding reads the accounts only as they are now
(below). Accounts kept in `accounts.json` by an earlier version are moved by
`lake exe pudding migrate`, which checks them and keeps the old file as
`accounts.json.migrated`; delete it once you no longer need it, since it holds
the old verifiers.

### Permissions

Every right is decided for a place, by one rule. A place is a scope and,
for a pointer, its name. `writersOf` says who may write it:

| Place | Writers |
| --- | --- |
| `public`, a pointer `SPACE/…` | that user, or that group's members |
| `public`, a pointer with no `/` | administrators (the site's own addresses) |
| `notes/NOTEBOOK`, a pointer `row/…` | editors who may open the notebook |
| `notes/NOTEBOOK`, anything else | nobody directly: it is the sharing protocol's, such as who has approved |
| any other scope | administrators |

and `readersOf` who may read a scope: everyone for `public`, those who may
open a notebook for its scope, and administrators for any other. The site's
permissions below are defined by this rule (`writersOf_page`, `writersOf_row`
and `writersOf_meta` prove which place each one is), and the database socket
asks it about every place a change lands in, so the two cannot disagree. An
administrator cannot publish into `ada/` through either.

Every change that someone makes through the site takes a permission, and a
permission is a proof about the accounts as they are at that moment.
`Auth.reading` takes the shared accounts lock, which every change to accounts
waits for, and hands its action the accounts as a `Current σ`. A permission
holds a user and the proof that those accounts allow them:

| Permission | Allows | Needed by |
| --- | --- | --- |
| `Publish c space` | putting pages in a namespace and taking them down | `Room.publishPage`, `unpublishPage`, `moveAddress` |
| `Write c notebook` | editing a notebook and sharing it | `Room.submit`, `Room.share` |
| `Edit c` | changing the site's data as an editor | `Workspace.publish`, through a plugin's action |
| `CommitTo c places` | a change landing in exactly these places, each allowed by the rule and the grant | the socket service's `commit` and `put` |

`σ` names one reading. A permission mentions it in its type, and `reading`
returns only values whose type was fixed before `σ` existed, so a permission
cannot be kept and used after the lock is released, when someone may have
been removed from a group. Hiding `σ` in a pair would need a value in
`Type 1`, which `IO` cannot return. The accounts in a `Current σ` cannot be
made up or read except through its functions. The command line acts as the
site's `Owner`, since whoever runs it can change the files anyway.

`lake exe capabilityTests` checks this. Building it checks that a permission
cannot leave its reading, and that accounts and permissions cannot be made up.
Running it checks that the database is committed to directly only in the few
places listed there, each of which takes a permission or an `Owner`, or saves
edits that permissions allowed, and that only the command line makes an
`Owner`.

### The database socket and grants

`lake exe pudding-db` serves the database on a local socket (port 55432, or
`PUDDING_DB_LISTEN_PORT`). Each request is one frame: a four-byte big-endian
length and a JSON object with an `op` and a `token`. `login` returns a token
for an account, and `read`, `query`, `pointer`, `pointers`, `public`, `commit`
and `put` use one. A `commit` or `put` may change only places the rule above
lets its account write, so a reader may publish in their own namespace through the
socket as on the site. `read`, a whole checkout with its authors and messages,
is for administrators.

The socket belongs to the administrators: they run it and may change what it
does. Others may use it only when an administrator opens it with
`lake exe pudding socket open` (`close` to undo), or `POST /api/auth/socket`
with `{"open": true}` and the header `X-Pudding-Action: socket`. Then they read
and commit what the rule above lets them, as on the site: public pages, the
notebooks they may open, their own namespace's pages. Each change is recorded in
the accounts' history, and every request checks the setting as it is then.

A program should get only what it needs. `grant` returns a token for the
socket that can do less than the token it was asked with: `read` and `write`
list the scopes it may read and commit to, `ops` the operations it may ask
for, and `seconds` how long it lasts, at most thirty days. Any list left out
keeps what the asking token had.

```json
{"op": "grant", "token": "…", "read": ["data"], "write": ["data"], "ops": ["query", "commit"], "seconds": 86400}
```

At each request, a grant can do what its account may do now and its limits
allow, so a grant never adds to an account: a reader's grant to write still
cannot commit. A grant made from a grant is narrower than both, and ends when
that grant ends. `revoke` ends the token it is sent with. Changing or
disabling an account ends all of its sessions and grants. Each grant is
recorded in the accounts' history with what it allows. A grant's token says it
is one, and the site refuses such tokens, so a grant cannot be used over HTTP
with its account's full rights; the socket also refuses a grant whose limits
are gone. `PUDDING_DB_TOKEN_FILE` can hold a grant, so the command line's
remote commits can be limited the same way.
