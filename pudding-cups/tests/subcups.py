"""Create root- and task-attached child groups through real staged transactions."""
from pathlib import Path
import tempfile
from urllib.error import HTTPError

from identities import server
from workspace import action, group


def test_subcups():
    with tempfile.TemporaryDirectory() as tmp:
        left, right = Path(tmp)/"left", Path(tmp)/"right"
        left.mkdir()
        right.mkdir()
        with server(left,"default",sync_cups=True) as a, server(right,"default",sync_cups=True) as b:
            from identities import cli
            alice,bob = [action(url,"workspace")["identity"]["id"] for url in (a,b)]
            cli(left,"seed",bob,b)
            cli(right,"seed",alice,a)
            gid=action(a,"create",name="Parent",members=[bob])
            action(b,"join",invite=group(a,gid)["invite"])
            action(a,"refresh",gid=gid)

            def spawn(parent,anchor,name,roster):
                action(a,"stage",op_name="subcup",args=dict(gid=parent,anchor=anchor,name=name,members=roster))
                rows=action(a,"staged",gid=parent)
                assert len(rows)==1 and name in rows[0]["diff"]
                assert not any(g["name"]==name for g in action(a,"workspace")["groups"])
                action(a,"commit",gid=parent,ids=[rows[0]["id"]])
                return next(e for e in group(a,parent)["events"] if e.get("title")==name)

            project=spawn(gid,gid,"Working group",[bob])
            assert not project["committed"] and project["parents"]==[gid]
            action(b,"approve",gid=gid,event=project["id"])
            action(a,"refresh",gid=gid)
            assert next(e for e in group(a,gid)["events"] if e["id"]==project["id"])["committed"]
            action(b,"join",invite=project["invite"])
            child=project["child"]
            assert group(b,child)["origin"]=={"cup":gid,"anchor":gid}
            action(a,"refresh",gid=child)
            task=action(a,"append",gid=child,event=dict(kind="task",description="Investigate",goal="Unit",
                                                         required=[alice],parents=[child],reward=0))
            try:
                action(a,"stage",op_name="subcup",args=dict(gid=child,anchor=task,name="Early",members=[]))
            except HTTPError as exc:
                assert exc.code==400
            else:
                raise AssertionError("pending task accepted")
            action(b,"refresh",gid=child)
            action(b,"approve",gid=child,event=task)
            action(a,"refresh",gid=child)
            nested=spawn(child,task,"Investigation",[alice])
            leaf=group(a,nested["child"])
            assert leaf["origin"]=={"cup":child,"anchor":task} and leaf["members"]==[alice]
            assert leaf["committed"] and not leaf["tasks"] and not group(a,child)["tasks"][0]["closed"]
            assert not any(g["id"]==leaf["id"] for g in action(b,"workspace")["groups"])
    print("Verified staged child groups, parent approval, nesting, task anchors and independent membership.")


if __name__=="__main__":
    test_subcups()
