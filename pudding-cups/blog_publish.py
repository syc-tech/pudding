"""Publish a Cup module's current approved Markdown to a stable public path."""
import argparse
from pathlib import Path
from tempfile import NamedTemporaryFile

import pudding_cups as cups
import groups


def current(state, module):
    # A private draft between publications still connects their ancestry.
    revisions = {eid: event["body"] for eid, event in state["events"].items()
                 if event["body"]["kind"] == "markdown"
                 and event["body"]["module"] == module and groups.committed(state, eid)}
    published = {eid for eid, body in revisions.items() if body.get("publish")}
    ancestors = set()
    pending = list(published)
    while pending:
        for parent in revisions[pending.pop()]["parents"]:
            if parent in revisions and parent not in ancestors:
                ancestors.add(parent)
                pending.append(parent)
    heads = published - ancestors
    if len(heads) > 1:
        raise ValueError("merge concurrent publications before exporting this module")
    # Check withdrawal last so removing the current text never revives an older one.
    return groups.active_seeds(state).get(next(iter(heads), None))


def publish(user, gid, module, root):
    if not all(cups.DIGEST.fullmatch(i) for i in (gid, module)):
        raise ValueError("expected Cup and module IDs")
    with cups.database() as db:
        state = groups.read(db, user["id"], gid)
    if not state or state["events"].get(module, {}).get("body", {}).get("format") != "markdown":
        raise ValueError("unknown Markdown module")
    path = root / gid / (module + ".md")
    event = current(state, module)
    if not event:
        path.unlink(missing_ok=True)
        return None
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as output:
        output.write(event["text"].encode("utf-8"))
    Path(output.name).replace(path)
    return path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cup")
    parser.add_argument("module")
    parser.add_argument("output", type=Path)
    parser.add_argument("--identity", default="default")
    args = parser.parse_args()
    with cups.database() as db:
        user = cups.resolve_identity(db, args.identity)
    if publish(user, args.cup, args.module, args.output):
        print(f"```cup\n{args.cup}/{args.module}\n```")
    else:
        print("No active publication. Removed any previous export.")
