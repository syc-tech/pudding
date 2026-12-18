"""Start a disposable, three-node Pudding Cups workshop from a clean checkout."""
from contextlib import ExitStack, contextmanager
from pathlib import Path
import argparse
import json
import shutil
import signal
import subprocess
import tempfile
import time
import webbrowser

from identities import cli, server
from workspace import action, append, group

ROOT = Path(__file__).resolve().parents[2]
CUP = "Proof workshop"
BOUNTY = "Prove the identity implication"
GOAL = "forall (P : Prop), P -> P"
TERM = "fun P => fun p => p"


@contextmanager
def workshop():
    subprocess.run(["lake", "build", "pudding-cups"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="pudding-cups-workshop-") as tmp, ExitStack() as stack:
        urls, keys, projects = {}, {}, {}
        for name, role in [("Bea","Bounty issuer"), ("Ari","Proof author"), ("Sam","Mesh observer")]:
            project = Path(tmp) / name
            project.mkdir()
            shutil.copyfile(ROOT/"lean-toolchain",project/"lean-toolchain")
            projects[name] = project
            keys[name] = json.loads(cli(project,"status"))["id"]
            log = stack.enter_context((project/"node.log").open("w"))
            urls[name] = stack.enter_context(server(project,"default",sync_cups=True,stderr=log))
            action(urls[name],"publish-profile",name=name,description=role,revision=0)
        for a,b in [("Bea","Ari"),("Ari","Bea"),("Ari","Sam"),("Sam","Ari")]:
            cli(projects[a],"seed",keys[b],urls[b])
        gid=action(urls["Bea"],"create",name=CUP,members=[keys["Ari"]])
        action(urls["Ari"],"join",invite=group(urls["Bea"],gid)["invite"])
        task=append(urls["Bea"],gid,kind="task",parents=[gid],description=BOUNTY,goal=GOAL,
                    required=[keys["Bea"]],reward=10)
        action(urls["Bea"],"refresh",gid=gid)
        action(urls["Ari"],"approve",gid=gid,event=task)
        action(urls["Ari"],"refresh",gid=gid)
        yield urls


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--open",action="store_true",help="open the three workspaces in browser tabs")
    args=parser.parse_args()
    def end_demo(signum, frame):
        raise SystemExit(0)
    signal.signal(signal.SIGTERM,end_demo)
    with workshop() as urls:
        for name,url in urls.items():
            print(f"{name}: {url}",flush=True)
            if args.open:
                webbrowser.open_new_tab(url)
        print("The bounty is open inside Proof workshop. Ctrl-C ends the demo.",flush=True)
        try:
            while True:
                time.sleep(1)
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
