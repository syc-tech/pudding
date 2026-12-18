"""Verify Lake dependency resolution with the publisher offline."""
import hashlib
import json
import sqlite3
import os
import subprocess
import tempfile
import time
from pathlib import Path
from urllib.request import urlopen

from identities import EXE, ENV, cli, server


def command(cwd, *args, env=None, ok=True):
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=90)
    assert (result.returncode == 0) == ok, (args, result.stdout, result.stderr)
    return result.stdout.strip()


def test_release():
    with tempfile.TemporaryDirectory() as tmp:
        pub, replica, router, consumer = [Path(tmp) / x for x in ("pub", "replica", "router", "consumer")]
        for path in (pub, replica, router, consumer):
            path.mkdir()
        toolchain = (EXE.parents[3] / "lean-toolchain").read_text()
        (pub / "lean-toolchain").write_text(toolchain)
        (pub / "lakefile.toml").write_text('name = "geometry"\n[[lean_lib]]\nname = "Geometry"\n')
        (pub / "Geometry.lean").write_text('def geometryAnswer : Nat := 42\n')
        command(pub, "git", "init", "-q")
        command(pub, "git", "add", "Geometry.lean", "lean-toolchain", "lakefile.toml")
        command(pub, "git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                "commit", "-qm", "first release")
        commit = command(pub, "git", "rev-parse", "HEAD")
        uid = json.loads(cli(pub, "status"))["id"]
        cli(pub, "release", "geometry", "v1.0")
        cli(pub, "release", "geometry", "v1.0", success=False)
        with server(pub, "default") as origin:
            cli(replica, "seed", uid, origin)
            cli(replica, "sync", uid)
        # Consumer only knows the router. The seeder registers itself, so the
        # router learns where to find this package without a manual reverse edge.
        with server(router, "default") as bootstrap:
            router_id = json.loads(cli(router, "status"))["id"]
            cli(replica, "seed", router_id, bootstrap)
            with server(replica, "default", advertise=True) as address:
                key = next(k.split("/")[3] for k in json.loads(cli(replica, "status"))["files"])
                for _ in range(50):
                    with urlopen(bootstrap + "/mesh/find/" + key, timeout=3) as response:
                        if address in json.load(response)["body"]["providers"].values():
                            break
                    time.sleep(.1)
                else:
                    raise AssertionError("provider did not register")
                cli(consumer, "seed", router_id, bootstrap)
                cli(consumer, "pin", "alice", uid)
                env = dict(ENV, PATH=str(EXE.parent) + os.pathsep + ENV["PATH"])
                (consumer / "lean-toolchain").write_text(toolchain)
                (consumer / "Main.lean").write_text('import Geometry\nexample : geometryAnswer = 42 := rfl\n')
                (consumer / "lakefile.toml").write_text(
                    'name = "consumer"\ndefaultTargets = ["Main"]\n[[lean_lib]]\nname = "Main"\n'
                    '[[require]]\nname = "geometry"\ngit = "cups://alice/geometry"\nrev = "v1.0"\n')
                command(consumer, "lake", "update", env=env)
                command(consumer, "lake", "build", env=env)
                lock = json.loads((consumer / "lake-manifest.json").read_text())
                assert lock["packages"][0]["rev"] == commit
                cli(consumer, "pin", "geometry", uid)
                assert commit in command(consumer, "git", "ls-remote", "cups://geometry", env=env)
                cli(consumer, "pin", "wrong", router_id)
                command(consumer, "git", "ls-remote", "cups://wrong/geometry", env=env, ok=False)
                # A seeder can substitute its own inventory, but cannot retag a
                # publisher's signed commit or replace its bundle undetected.
                with sqlite3.connect(replica / ".pudding-cups/store.sqlite3") as db:
                    path, record_hash, raw = db.execute(
                        "SELECT path,hash,data FROM files JOIN objects USING(hash) "
                        "WHERE path LIKE '%/record'").fetchone()
                    record = json.loads(raw)
                    bundle_hash = record["body"]["bundle"]
                    db.execute("UPDATE objects SET data=? WHERE hash=?", (b"invalid", bundle_hash))
                    db.commit()
                    command(consumer, "git", "ls-remote", "cups://geometry", env=env, ok=False)
                    record["body"]["tag"] = "forged"
                    altered = json.dumps(record).encode()
                    altered_hash = hashlib.sha256(altered).hexdigest()
                    db.execute("INSERT INTO objects VALUES(?,?)", (altered_hash, altered))
                    db.execute("UPDATE files SET hash=? WHERE path=?", (altered_hash, path))
                    db.commit()
                    failure = subprocess.run(["git", "ls-remote", "cups://geometry"], cwd=consumer,
                                             env=env, capture_output=True, text=True, timeout=15)
                    assert failure.returncode and "no verified release" in failure.stderr, failure.stderr
    print("Passed offline-publisher Lake update and build through a discovered seeder.")


if __name__ == "__main__":
    test_release()
