# Tasks

Next steps and open issues for permissions, groups and the socket. The design behind them is in
`design/labels.md`. The last three commits on `main` (ff210d9, a77afe6, 2857fa7) are not pushed.

## Next steps

These follow the steps in `design/labels.md`, in order.

1. **Labels as a refactor.** Add `Label`, `Principal`, `labelOf : Place → Label` and
   `principalOf : State → user → Principal`. Restate `writersOf`/`readersOf` and the checks built on them
   (`mayOpen`, `mayWrite`, `mayPublish`, `visible`, `mayCommit`) as flow checks. Prove each one equal to
   today's function, which stays as its specification. Behaviour does not change.
2. **Role changes move, credentials end.** Each request already uses current rights, so a role or group
   change need not end sessions and grants. Only a password change or disabling an account should.
   - Give grants an id and a listing, and let people revoke a grant by id.
3. **Grants as label bounds.** A grant states clearance, authority and declassify bounds. Its audit message
   says what it can copy where. Keep the scope lists as a separate limit on which places a grant can reach.
4. **Labels for new scopes.** Store the label table in the accounts database, so an administrator can label
   a scope such as `data` (with an audit record) instead of it falling back to `site`.
5. **The floating label.** Add a `Labelled σ` monad over `Current σ` that raises the current secrecy on each
   read and checks each write. Move sharing and plugins onto it first. `Publish` becomes declassify plus
   write.
6. **The dependency DAG in history.** A commit records the places its writer read. This changes the history
   format, so it comes last.

## Open issues

### Groups

- **A fork starts empty.** Pages and notebooks stay with the original group. Decide whether a fork may copy
  them, and with whose agreement, since copying is a flow out of the original.
- **A fork can lose its name.** If the new name is taken while the fork waits for approvals, the proposal
  closes. It could ask for a new name instead.
- **Consensus is unanimous only.** One member who never answers blocks every join. Options for later:
  expiry, quorum rules a group chooses for itself (by unanimous agreement), or a fork as the way out (which
  already works).
- **Legacy owners are dropped.** `decodeGroup` reads groups that had owners and keeps only their members.
  Check that no site relied on owners.

### The socket

- **Closed by default.** Before 2857fa7, readers could always read public pages through the socket. Sites
  that rely on that need `pudding socket open` once. Mention it in release notes.
- **`read` (a whole checkout) is still administrators only.** A filtered checkout that holds only the places
  the caller may read would let non-administrators use it once the socket is open.
- **More than one setting.** Administrators who want a different policy change the listener code. If that
  happens often, a policy in the accounts database could replace the code change.

### Rules

- **Not proved yet:** that the site and the socket call the same rule for every action. Today it holds by
  construction (both call `State.writes`/`State.reads`), and `placeTests` checks examples. Step 1 above
  turns it into theorems.
- **Protocol places.** Everything in `notes/NB` that is not a row is `.protocol`, so nobody writes it
  directly. New kinds of notebook state must go through a protocol action, or they will be unwritable.

### Housekeeping

- The test site in the scratchpad has a `math-club-2` group left over from the browser check of forks.
