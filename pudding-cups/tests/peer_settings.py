"""Account-scoped peer defaults, migration, editing, and backup persistence."""
import json
from pathlib import Path
import sqlite3
import tempfile
from unittest.mock import patch
from urllib.error import HTTPError

from identities import ENV, cli, server
from workspace import action


def test_peers():
    with tempfile.TemporaryDirectory() as tmp, patch.dict(ENV, PUDDING_CUPS_NO_DEFAULT_PEER="0"):
        project=Path(tmp)
        account=json.loads(cli(project,"status"))
        default=account["seeds"]
        assert list(default.values())==["http://bootstrap.leanbeans.dev:7331"]
        bootstrap=next(iter(default))
        cli(project,"new","guest")
        guest=json.loads(cli(project,"--identity","guest","status"))["id"]
        # Simulate a pre-defaults database with one customized and one empty account.
        custom="http://127.0.0.1:19001"
        with sqlite3.connect(project/".pudding-cups/store.sqlite3") as db:
            db.execute("DROP TABLE peer_migrations")
            db.execute("DELETE FROM seeds")
            db.execute("INSERT INTO seeds VALUES(?,?,?)",(guest,account["id"],custom))
        with server(project,"default",workspace=True) as local:
            def peers(who=None):
                return action(local,"workspace",_account=who)["configuredPeers"]
            assert peers()==default and peers(guest)=={account["id"]:custom}
            action(local,"save-peer",id=guest,url=custom+"/")
            assert peers()==dict(default,**{guest:custom})
            action(local,"save-peer",id=guest,url="https://example.test")
            try:
                action(local,"save-peer",id=guest,url="https://example.test/path")
            except HTTPError as e:
                assert e.code==400
            else:
                raise AssertionError("invalid peer URL accepted")
            assert peers()[guest]=="https://example.test"
            action(local,"remove-peer",id=guest)
            action(local,"remove-peer",id=bootstrap)
            assert peers()=={} and peers(guest)=={account["id"]:custom}
        assert json.loads(cli(project,"status"))["seeds"]=={}
        cli(project,"export","backup")
        restored=project/"restored"
        restored.mkdir()
        cli(restored,"import",str(project/"backup"))
        assert json.loads(cli(restored,"status"))["seeds"]=={}
    print("Verified peer defaults, migration, account switching, URL editing, removal and backup restore.")


if __name__=="__main__":
    test_peers()
