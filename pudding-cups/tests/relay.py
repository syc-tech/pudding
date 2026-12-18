"""Exercise the public relay using disposable peers, signed requests and inert files."""
import json
from pathlib import Path
import sqlite3
import tempfile
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from identities import cli, inventory, server
from workspace import action, group


def test_relay():
    with tempfile.TemporaryDirectory() as directory:
        left, relay, right = [Path(directory)/name for name in ("left","relay","right")]
        for project in (left,relay,right):
            project.mkdir()
        alice, router, bob = [json.loads(cli(p,"status"))["id"] for p in (left,relay,right)]
        data=b"inert project contents\n"
        (left/"sample.lean").write_bytes(data)
        h=cli(left,"publish","sample.lean")
        with server(left,"default",sync_cups=True) as a, server(relay,"default") as r, server(right,"default",sync_cups=True) as b:
            for project,peer,url in [(left,router,r),(relay,alice,a),(relay,bob,b),(right,router,r)]:
                cli(project,"seed",peer,url)
            caps=inventory(r)["capabilities"]
            assert "mesh-relay-v1" in caps and "proof-bounties-v1" not in caps
            for path in ("/proof/invoke","/proof/submit","/node/ui/workspace","/node/ui/join"):
                req=Request(r+path,data=b"{}",headers={"Origin":r,"Content-Type":"application/json"})
                try:urlopen(req,timeout=5)
                except HTTPError as err:assert err.code==404
                else:raise AssertionError(path+" was available on a relay")
            assert action(b,"profiles")["items"]==[]
            action(a,"publish-profile",name="Alice",description="",revision=0)
            assert action(b,"profiles")["items"][0]["name"]=="Alice"
            gid=action(a,"create",name="Members only",members=[bob])
            action(b,"join",invite=group(a,gid)["invite"])
            assert group(a,gid)["committed"]
            cli(relay,"sync",alice)
            assert inventory(r)["files"]["seeds/"+alice+"/sample.lean"]==h
            with urlopen(r+"/objects/"+h) as obj:assert obj.read()==data
            with sqlite3.connect(relay/".pudding-cups/store.sqlite3") as db:
                assert db.execute("SELECT count(*) FROM replicas").fetchone()==(0,)
        # A restart with saved memberships and redirected stdin also defaults to serving bytes.
        with server(left,"default",implicit=True) as a:
            assert inventory(a)["capabilities"]==caps
        with server(left,"default",workspace=True) as a, server(right,"default",sync_cups=True) as b:
            for p,peer,url in [(left,bob,b),(right,alice,a)]:
                cli(p,"seed",peer,url)
            for path in ("/proof/invoke","/proof/submit"):
                try:urlopen(Request(a+path,data=b"{}"),timeout=5)
                except HTTPError as err:assert err.code==404
                else:raise AssertionError("workspace exposed peer proof execution")
            eid=action(b,"append",gid=gid,event=dict(kind="profile",title="Updated",description="",parents=[gid]))
            assert alice in action(b,"refresh",gid=gid)
            assert all(e["id"]!=eid for e in group(a,gid)["events"])
            action(a,"refresh",gid=gid)
            assert any(e["id"]==eid for e in group(a,gid)["events"])
    print("Relay forwarded discovery and sealed replication, served mirrored bytes and held zero cup replicas.")


if __name__=="__main__":test_relay()
