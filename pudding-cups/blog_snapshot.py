"""Export one committed, public Markdown revision from a local Cup replica."""
import argparse
from pathlib import Path

import pudding_cups as cups
import groups


def snapshot(user, gid, revision, posts):
    with cups.database() as db:
        state = groups.read(db, user["id"], gid)
    event = groups.active_seeds(state).get(revision) if state else None
    if not event or event["kind"] != "markdown":
        raise ValueError("expected an approved, published Markdown revision")
    data = event["text"].encode("utf-8")
    pin = cups.digest(data)
    directory = posts / ".cups"
    directory.mkdir(exist_ok=True)
    path = directory / (pin + ".md")
    try:
        with path.open("xb") as output:
            output.write(data)
    except FileExistsError:
        if path.read_bytes() != data:
            raise ValueError(f"changed snapshot at {path}")
    return pin


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cup")
    parser.add_argument("revision")
    parser.add_argument("posts", type=Path)
    parser.add_argument("--identity", default="default")
    args = parser.parse_args()
    with cups.database() as db:
        user = cups.resolve_identity(db, args.identity)
    digest = snapshot(user, args.cup, args.revision, args.posts)
    print(f"```cup\n{digest}\n```")
