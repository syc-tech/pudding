#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Finder and desktop menu launches may omit the user's toolchain directories.
PATH="$PATH:$HOME/.elan/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin"
export PATH
if ! command -v lake >/dev/null; then
    echo "Install Lean and Lake from https://lean-lang.org/install/ and run this installer again." >&2
    exit 1
fi
if ! command -v python3 >/dev/null || ! python3 -c 'import sys; sys.exit(sys.version_info < (3,9))'; then
    echo "Install Python 3.9 or newer and run this installer again." >&2
    exit 1
fi
if [ -x ./bin/pudding-cups ]; then
    exec ./bin/pudding-cups install-desktop
fi
# In a source checkout this script sits one folder below the lakefile.
[ -f lakefile.lean ] || cd ..
exec lake exe pudding-cups install-desktop
