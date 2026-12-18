"""Install the committed package into a separate Lake project and clone a sibling cup."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from unittest.mock import patch

import identities
from workspace import action

SOURCE = Path(__file__).resolve().parents[2]


def test_dependency():
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        host = root / "host"
        host.mkdir()
        env = dict(os.environ, PUDDING_CUPS_NO_DEFAULT_PEER="1")
        def run(*args, **extra):
            return subprocess.run(args, cwd=host, env=dict(env, **extra), capture_output=True,
                                  text=True, check=True, timeout=180).stdout.strip()

        (host/"lean-toolchain").write_bytes((SOURCE/"lean-toolchain").read_bytes())
        (host/"Main.lean").write_text('def main : IO Unit := IO.println "host application"\n')
        rev = subprocess.check_output(["git","rev-parse","HEAD"],cwd=SOURCE,text=True).strip()
        (host/"lakefile.toml").write_text(f'''name = "consumer"
[[lean_exe]]
name = "host"
root = "Main"
[[require]]
name = "pudding"
git = "{SOURCE.as_uri()}"
rev = "{rev}"
''')
        run("git","init","-q")
        run("lake","update","pudding")
        assert run("lake","exe","host") == "host application"
        uid=json.loads(run("lake","exe","pudding/pudding-cups","status"))["id"]
        assert (host/".pudding-cups/store.sqlite3").is_file()
        run("git","check-ignore","-q",".pudding-cups/store.sqlite3")
        assert set(host.glob("*.lean")) == {host/"Main.lean"}
        dep = host/".lake/packages/pudding"
        assert not (dep/".pudding-cups").exists()
        with patch.object(identities,"EXE",dep/".lake/build/bin/pudding-cups"), identities.server(host,"default",workspace=True) as url:
            gid=action(url,"workspace")["personal"]
        run("lake","build","pudding/git-remote-cup")
        run("lake","env","git","clone",f"cup://{gid}/{uid}","../my-cup", PUDDING_CUPS_PROJECT=str(host))
        run("lake","env","git","-C","../my-cup","fetch",PUDDING_CUPS_PROJECT=str(host))
        assert (root/"my-cup/.git").is_dir()
        print("Verified Lake dependency, host Main, private ignored state and sibling checkout.")


if __name__ == "__main__":
    test_dependency()
