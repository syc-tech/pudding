#!/bin/bash
# Invoked as the unprivileged builder. Only stdout carries the binary.
set -euo pipefail
umask 077
revision=${1:?expected Git revision}
[[ $revision =~ ^[a-f0-9]{40}$ ]]
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
{
    git init --quiet
    git fetch --quiet --depth=1 "$PUDDING_CUPS_REMOTE" refs/heads/main
    test "$(git rev-parse FETCH_HEAD)" = "$revision"
    git checkout --quiet --detach FETCH_HEAD
    lake build pudding-cups
    python3 pudding-cups/tests/mailbox.py
    python3 pudding-cups/tests/relay.py
} >&2
cat .lake/build/bin/pudding-cups
