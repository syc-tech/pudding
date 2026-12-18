"""Exercise atomic staging, account isolation, and delivery to another group member."""
import json
from pathlib import Path
import tempfile
from urllib.error import HTTPError

from identities import cli, server
from workspace import action, group
from cup_repo import git


def test_staging():
    with tempfile.TemporaryDirectory() as tmp:
        project=Path(tmp)
        cli(project,"new","guest")
        guest=json.loads(cli(project,"status",identity="guest"))["id"]
        with server(project,"default",sync_cups=True) as url:
            def stage(op,account=None,**args):
                action(url,"stage",op_name=op,args=args,_account=account)
            def commit(account=None,gid=None):
                scope={"gid":gid} if gid else {}
                rows=action(url,"staged",_account=account,**scope)
                assert all(r["diff"] for r in rows)
                return action(url,"commit",ids=[r["id"] for r in rows],_account=account,**scope)
            stage("create",name="Reading group",members=[guest])
            stage("publish-profile",name="Founder",description="",revision=0)
            stage("publish-profile",name="Conflicting draft",description="",revision=0)
            assert not action(url,"staged",_account=guest)
            try:
                commit()
            except HTTPError as e:
                assert "profile changed" in e.msg
            else:
                raise AssertionError("conflicting transaction succeeded")
            ws=action(url,"workspace")
            assert ws["profile"] is None and ws["staged"]==3
            assert all(g["name"]!="Reading group" for g in ws["groups"])
            action(url,"unstage",id=action(url,"staged")[-1]["id"])
            commit()
            ws=action(url,"workspace")
            cup=next(g for g in ws["groups"] if g["name"]=="Reading group")
            gid=cup["id"]
            guest_remote=f"cup://{gid}/{guest}"
            git(project,project,"ls-remote",guest_remote,ok=False)
            stage("join",account=guest,invite=cup["invite"])
            assert not commit(guest)["pending"]
            (project/"shared.txt").write_text("first snapshot")
            home=ws["personal"]
            for account,scope in [(None,home),(None,gid),(guest,gid)]:
                action(url,"stage-file",_account=account,gid=scope,path="shared.txt")
            personal_row,cup_row,guest_row=[action(url,"staged",gid=scope,_account=who)[0]
                                              for who,scope in [(None,home),(None,gid),(guest,gid)]]
            for ids in ([personal_row["id"],cup_row["id"]],[guest_row["id"]]):
                try:action(url,"commit",gid=gid,ids=ids)
                except HTTPError as err:assert err.code==400
                else:raise AssertionError("mixed staging contexts accepted")
            (project/"shared.txt").write_text("edited after staging")
            action(url,"commit",gid=home,ids=[personal_row["id"]])
            change=next(e for e in group(url,home)["events"] if e["kind"]=="git-change")
            diff=action(url,"git-diff",gid=home,event=change["id"])["diff"]
            assert "+first snapshot" in diff and "edited after staging" not in diff
            for who,row in [(None,cup_row),(guest,guest_row)]:
                assert action(url,"staged",gid=gid,_account=who)==[row]
                action(url,"unstage",_account=who,id=row["id"])
            stage("append",gid=gid,event=dict(kind="profile",title="Readers",description="Shared reading",parents=[gid]))
            assert not commit(gid=gid)["pending"]
            replica=next(g for g in action(url,"workspace",_account=guest)["groups"] if g["id"]==gid)
            assert replica["profile"] is None
            stage("approve",account=guest,gid=gid,event=replica["events"][0]["id"])
            assert group(url,gid)["name"]=="Reading group"
            delivery=commit(guest,gid)
            if delivery["pending"]:
                assert not action(url,"refresh",gid=gid,_account=guest)
            assert group(url,gid)["profile"]["description"]=="Shared reading"
            assert action(url,"workspace")["profile"]["name"]=="Founder"
            assert replica["remote"]==cup["remote"]=="cup://"+gid
            git(project,project,"clone",guest_remote,"guest-checkout")
            checkout=project/"guest-checkout"
            git(checkout,project,"-c","user.name=Guest","-c","user.email=guest@example.test",
                "commit","--allow-empty","-m","Guest proposal")
            git(checkout,project,"push","origin","HEAD:refs/heads/proposals/guest")
            replica=next(g for g in action(url,"workspace",_account=guest)["groups"] if g["id"]==gid)
            assert next(e for e in replica["events"] if e["kind"]=="git-change")["author"]==guest
    print("Passed atomic rollback, staging isolation, membership and profile delivery.")


if __name__=="__main__":
    test_staging()
