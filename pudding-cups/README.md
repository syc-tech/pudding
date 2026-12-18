# Pudding Cups

Pudding Cups is a peer-to-peer workspace for groups to share Lean proofs, notes, and files. A group is
called a **cup**. It is part of [Pudding](../README.md) and builds from the same Lake package.
[Field guide](docs/site/index.html)

Its runtime is Python on SQLite, carried inside a Lean executable. It is being moved onto Pudding's database
and into Lean. So far keys and signatures are Lean (`core/PuddingCore/Signing.lean`): Ed25519 keys and
OpenSSH-format signatures, the same ones Pudding's accounts have.

## Build and run

On macOS or Linux, start with Lean and Lake, Python 3.9+, Git and a C compiler. Building the
desktop app also requires Cargo and the [Tauri prerequisites](https://v2.tauri.app/start/prerequisites/).

From the Pudding checkout:

```sh
lake build pudding-cups
lake exe pudding-cups --web
```

Use `--gui` for the desktop window, or omit the flag for the terminal. Accounts and cups live in the
Git-ignored `.pudding-cups/` directory of the folder you start it in.

## Use it from another Lean project

Add Pudding to your project's `lakefile.toml`:

```toml
[[require]]
name = "pudding"
git = "https://github.com/syc-tech/pudding.git"
rev = "main"
```

For `lakefile.lean`, use `require pudding from git "https://github.com/syc-tech/pudding.git" @ "main"`.
From the project root, run:

```sh
lake --keep-toolchain update pudding
lake exe pudding/pudding-cups install-desktop
```

`install-desktop` sets up a desktop workspace in `~/.pudding-cups` and adds **Pudding Cups** to
`~/Applications` on macOS or the applications menu on Linux. For a project workspace, run
`lake exe pudding/pudding-cups --gui` from the project root.

For a separate Git checkout of a joined cup, run these commands from the host project, substituting its cup
ID and your account ID. The destination can be a sibling directory:

```sh
lake build pudding/git-remote-cup
PUDDING_CUPS_PROJECT="$PWD" lake env git clone "cup://CUP_ID/ACCOUNT_ID" ../my-cup
PUDDING_CUPS_PROJECT="$PWD" lake env git -C ../my-cup fetch
```

## Tests

Build first, then run each file in `tests/` with Python:

```sh
lake build pudding-cups git-remote-cup git-remote-cups
python3 pudding-cups/tests/workspace.py
```

`signing.py` compares Lean's keys and signatures with `ssh-keygen`, so it needs OpenSSH 8.2+.
`project_dependency.py` installs the committed `HEAD` into a fresh project, so it tests the last commit and
not the working tree. `browser_demo.py` and `browser_events.py` need Playwright.

## Renamed from Lean Beans

This project was Lean Beans. The rename changed the state directory, the Git remote schemes (`cup://`,
`cups://`) and every signing domain, so stores, backups and peers from Lean Beans do not work with it. The
public bootstrap peer at `bootstrap.leanbeans.dev` still runs Lean Beans until it is redeployed from this
repository with the scripts in `deploy/gcp/`.
