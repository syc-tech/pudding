# Labels: permissions as positions in a flow of information

This note proposes replacing Pudding's separate permission checks with one model: every place that holds
data has a label, every principal has a position, and reading and writing are both checks of one ordering.
It describes what we have, the model, how today's rules map onto it, what can be proved, and the steps to
get there. Nothing here is built yet.

## Where we are

Permissions are proofs about the accounts as they are now (`Auth.Current σ`), made by five separate
functions in `core/PuddingCore/Accounts.lean`:

| Check | Rule today |
| --- | --- |
| `mayOpen id notebook` | `SPACE/NAME` needs the user's or a group's namespace, or administrator; any other notebook, any enabled account |
| `mayWrite id notebook` | `mayOpen` and the role is not reader |
| `mayPublish id space` | `space` is the user's login, one of their groups, or `""` for administrators |
| `mayRead id scope` (socket) | administrators every scope, others `public` |
| `mayCommit id limits scopes` (socket) | administrator, and the grant's `write` list allows each scope |

Each is right on its own, but nothing relates them, and two of them already disagree: an administrator
cannot publish into `ada/` through the site (`mayPublish` leaves out other people's namespaces) but can
commit any pointer in `public`, `ada/` included, through the socket. Grants add a third vocabulary, lists
of scope names, which narrows reading and writing separately.

## The idea

Information moves along edges. `A → B` means A's data goes into B. B reading from A and A writing to B are
the same edge, seen from either end. Order the places by these edges and each right becomes a question of
position: you may read what is below you and write what is above you. Two places that can each read and
write the other are in the same class, and collapsing the classes leaves a DAG, the label lattice. Places
with the same label are interchangeable as far as permissions go.

One order is not enough, though. Secrecy asks where data may go; integrity asks whom a place trusts. With
secrecy alone, an administrator reads everything, so everything is below them, so anyone may write up into
what administrators read. Integrity runs the other way: a place trusts some writers and no others. So a
label has two parts, one for each direction. This is the decentralised label model of Myers and Liskov,
and DC labels in Stefan et al.'s LIO, cut down to what Pudding needs.

## The model

**Tags.** A tag is a namespace (a login or a group name) or one of three tags that roles give: `members`
(any enabled account), `editors` (editors and administrators) and `site` (administrators).

**Place.** A place is a scope and a pointer-name prefix, such as `public` with names under `ada/`, or the
scope `notes/club/minutes`. Values do not carry labels: the same value can sit in two places, and a value's
hash must not depend on who may read it. A label belongs to the place.

**Label of a place.** Two sets of tags:

- `secrecy`: whose data this is. Reading it needs clearance for every one of these tags. More tags is more
  secret, and the empty set is public.
- `writers`: whose say-so it needs. Writing it needs authority for every one of these tags.

**Principal.** What someone may do right now, computed from the accounts and narrowed by a grant:

- `clearance`: the tags they may read.
- `authority`: the tags they may write as (endorse).
- `declassify`: the tags they may remove from data's secrecy, which is what publishing is.

**Rules.** A computation inside Pudding carries a current secrecy `L`, starting empty.

- Reading place `P` needs `secrecy P ⊆ clearance`, and then `L := L ∪ secrecy P`.
- Writing place `P` needs `writers P ⊆ authority` and `L \ declassify ⊆ secrecy P`.

The second condition is the flow check: what you have read may go only somewhere at least as secret,
unless you own those tags. Narrowing a principal is intersection of all three sets, which is the meet, so
a grant made from a grant is narrower than both, as now.

**Labels float inside Pudding and are pinned at its edges.** A browser or a socket client is outside.
Pudding cannot see what a person does with what they read, so data arriving from outside comes in with
`L = ∅`, and for outside clients the rules are access control: clearance bounds what they read, authority
bounds where they write. The floating label matters for code Pudding runs itself: sharing a notebook,
plugins, translations, derived pages. That is where a leak would be Pudding's fault. A grant that can read
`ada` and write a place without `ada` in its secrecy can copy ada's data there; the grant's audit message
should say so.

## Today's rules as labels

| Place | `secrecy` | `writers` |
| --- | --- | --- |
| `public`, names under `SPACE/` | ∅ | `SPACE` |
| `public`, names with no `/` | ∅ | `site` |
| `notes/SPACE/NAME` | `SPACE` | `SPACE`, `editors` |
| `notes/NAME` | `members` | `editors` |
| `files`, `rules`, `import`, `plugin:*`, any other scope | `site` | `site` |

| Principal | `clearance` | `authority` | `declassify` |
| --- | --- | --- | --- |
| reader `ada` | `ada`, her groups, `members` | `ada`, her groups | `ada`, her groups |
| editor `ada` | the same | the same, `editors` | the same, `members` |
| administrator | every tag | own, groups, `editors`, `site` | every tag |

Checking the old functions against this:

- `mayOpen` is reading `notes/…`. `mayWrite` is writing it: a reader holds `ada` but not `editors`, so she
  cannot edit her own notebook, as now.
- `mayPublish` is the `writers` half of writing `public/SPACE/…`. An administrator's authority leaves out
  `ada`, as now.
- Sharing a notebook is the floating label at work. The page is built from `notes/club/x`, so `L = {club}`.
  Writing it to `public/club/…` (secrecy ∅) must drop `club`. Today sharing already waits until every
  member of the notebook has approved, which is declassification by each owner. In this model, a
  notebook's secrecy can be extended with its contributors' tags, and then unanimous approval is exactly
  each of them declassifying their own.
- Taking a page down is a write of "nothing", so it needs only `writers`. A reader may take down her own
  pages, as now.

## What can be proved, and what cannot

Proved in Lean:

- The label laws: both parts form a lattice under the orders above, and narrowing is the meet.
- **Refinement.** With the label table above, each old function is equal to its flow check, for every
  state and every input. That makes step 1 a refactor with a theorem, not a rewrite on trust. Where the
  proof fails, it has found a place where today's rules are not what we thought.
- That permissions keep the shape they have: `Flow c P` is a proof made inside `reading`, and the σ trick
  keeps it there.

Not proved:

- **Noninterference for the whole program.** LIO proves it for its calculus. In Pudding, the floating
  label is enforced only for code that reads through it. Code that reads the database another way is held
  back by the capability lint, as now, not by a theorem.
- **Anything about outside clients beyond access control.** See "pinned at its edges".

## Steps

1. **Labels as a refactor.** `Label`, `Principal`, `labelOf : Place → Label` (the table above) and
   `principalOf : State → user → Principal`. `mayOpen`, `mayWrite`, `mayPublish`, `mayRead` and
   `mayCommit` become flow checks, each with the refinement theorem against the old function, kept as
   its specification. Tags are kept as sorted lists without duplicates, so equality is structural and
   no Mathlib is needed. Behaviour does not change.
2. **Role changes move, credentials end.** Since each request already uses current rights, a role or
   group change need not end sessions or grants; only a password change or disabling should. Grants get
   an id, a listing, and revoke by id.
3. **Grants as label bounds.** A grant states a clearance, authority and declassify bound, and the audit
   message says what it can copy where. The current scope lists stay, as a separate limit on which
   places a grant can name: labels say which flows are allowed, and lists say which objects a program can
   reach, and the two are different questions.
4. **Labels for new scopes.** The label table lives in the accounts database, so an administrator can
   give a scope such as `data` a label, with an audit record, instead of the `site` default.
5. **The floating label.** A `Labelled σ` monad over `Current σ` that raises `L` on each read and checks
   each write. Sharing and plugins go through it first. `Publish` becomes declassify plus write.
6. **The dependency DAG in history.** A commit records the places its writer read. This changes the
   format, so it comes last. It makes provenance queryable ("what was this page built from?") and is what
   floating integrity, data-level trust rather than writer-level, would need.

## Decisions made

- **The site and the socket cannot disagree.** Both ask one rule, `writersOf` and `readersOf` over places
  (`core/PuddingCore/Accounts.lean`), so an administrator writes into nobody's namespace through either.
  A third kind of writer came out of it: a notebook's sharing state (who has approved) is the protocol's,
  and nobody writes it directly, or approvals could be forged.
- **Groups change by unanimous agreement.** There are no owners. Joining is proposed like a pull request
  and takes effect when every member and the newcomer approve. Nobody is removed: members who want to go on
  without someone fork the group under a new name, which everyone in the fork must approve, and the
  original group keeps its name and pages. Agreement is always unanimous within the group a proposal would
  make (`State.approvers`), and nobody can take a group from the others. Anyone may leave.
- **The socket is the administrators'.** They own its listener and may change it. A single setting lets
  everyone else connect, and then the one rule decides what they may read and write, as on the site.
