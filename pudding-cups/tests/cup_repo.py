"""Exercise real Git proposals, approval, public clone and DAG bindings."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.error import HTTPError
from identities import EXE, cli,server
from workspace import action,append,group


def git(cwd,project,*args,url=None,ok=True):
    env=dict(os.environ,PATH=str(EXE.parent)+os.pathsep+os.environ["PATH"],PUDDING_CUPS_PROJECT=str(project))
    if url:env["PUDDING_CUPS_NODE"]=url
    p=subprocess.run(["git",*args],cwd=cwd,env=env,capture_output=True,text=True,timeout=60)
    assert (p.returncode==0)==ok,(args,p.stdout,p.stderr)
    return p.stdout.strip()


def test():
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        a,b,c=[root/k for k in "abc"]
        for p in (a,b,c):p.mkdir()
        alice,bob,observer=[json.loads(cli(p,"status"))["id"] for p in (a,b,c)]
        with server(a,"default",sync_cups=True) as left,server(b,"default",sync_cups=True) as right,server(c,"default",sync_cups=True) as outside:
            for project,peer,url in [(a,bob,right),(b,alice,left),(c,bob,right),(b,observer,outside)]:
                cli(project,"seed",peer,url)
            gid=action(left,"create",name="Reviewers",members=[bob])
            action(right,"join",invite=group(left,gid)["invite"])
            def review(eid):
                action(left,"refresh",gid=gid)
                action(right,"approve",gid=gid,event=eid)
                action(right,"refresh",gid=gid)
            remote="cup://"+gid
            git(root,a,"clone",remote,"work")
            work=root/"work"
            base=git(work,a,"rev-parse","HEAD")
            (work/"demo.txt").write_text("proposed change\n")
            git(work,a,"add","demo.txt")
            git(work,a,"-c","user.name=Demo","-c","user.email=demo@example.test","commit","-m","A reviewed change")
            tip=git(work,a,"rev-parse","HEAD")
            git(work,a,"push","origin","HEAD:refs/heads/proposals/demo")
            change=next(e for e in group(left,gid)["events"] if e["kind"]=="git-change")
            assert "+proposed change" in action(left,"git-diff",gid=gid,event=change["id"])["diff"]
            assert git(work,a,"ls-remote","origin","main").startswith(base)
            git(root,c,"ls-remote",remote,url=outside,ok=False)
            review(change["id"])
            assert git(work,a,"ls-remote","origin","main").startswith(tip)
            public=append(left,gid,kind="git-public",parents=[change["id"]],commit=tip)
            git(root,c,"ls-remote",remote,url=outside,ok=False)
            review(public)
            git(root,c,"clone",remote,"public",url=outside)
            assert (root/"public"/"demo.txt").read_text()=="proposed change\n"
            assert "refs/heads/events" not in git(root,c,"ls-remote",remote,url=outside)
            task=append(left,gid,kind="task",parents=[gid],goal="True",description="Parent",required=[alice],reward=1)
            review(task)
            sub=append(left,gid,kind="task",parents=[task],goal="True",description="Child",required=[alice],reward=2)
            review(sub)
            value=append(left,gid,kind="binding",parents=[gid],title="Witness",goal="True",term="True.intro")
            review(value)
            for folder in (task,sub):
                link=append(left,gid,kind="reference",parents=[folder,value],title="witness")
                review(link)
                proof=append(left,gid,kind="proof",parents=[folder],term="witness",uses=[link])
                action(left,"refresh",gid=gid)
                action(right,"refresh",gid=gid)
            try:
                append(left,gid,kind="reference",parents=[sub,task],title="cycle")
            except HTTPError as err:assert err.code==400
            else:raise AssertionError("accepted a cycle")
            assert group(left,gid)["points"]["total"]=="3"
            cli(c,"sync",bob)
        with server(c,"default",sync_cups=True) as seed_only:
            git(root,c,"clone",remote,"offline-public",url=seed_only)
            assert (root/"offline-public"/"demo.txt").read_text()=="proposed change\n"
    print("Passed private clone, reviewed push, public clone, subtasks and shared Lean bindings.")


if __name__=="__main__":test()
