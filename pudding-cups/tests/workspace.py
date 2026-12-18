"""End-to-end workspace checks on a three-node line. Run after lake build."""
import hashlib
import json
from pathlib import Path
import tempfile
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from identities import cli, server


def action(url, /, op, **args):
    req = Request(url + "/node/ui/" + op, data=json.dumps(args).encode(),
                  headers={"Origin": url, "Content-Type": "application/json"})
    try:
        with urlopen(req, timeout=40) as r:
            return json.load(r)
    except HTTPError as e:
        e.msg = e.read().decode()
        raise


def group(url, gid):
    return next(g for g in action(url, "workspace")["groups"] if g["id"] == gid)


def append(url, gid, **event):
    return action(url, "append", gid=gid, event=event)


def test_workspace():
    with tempfile.TemporaryDirectory() as tmp:
        a, r, b = [Path(tmp) / s for s in ("a", "router", "b")]
        for path in (a,r,b):
            path.mkdir()
        alice, router, bob = [json.loads(cli(p,"status"))["id"] for p in (a,r,b)]
        bid = cli(b,"bounty","True -> True","--reward","10")
        with server(a,"default",sync_cups=True) as left, server(r,"default",sync_cups=True) as mid, server(b,"default",sync_cups=True) as right:
            for src, peer, url in ((a,router,mid),(b,router,mid),(r,alice,left),(r,bob,right)):
                cli(src,"seed",peer,url)
            with urlopen(left) as html:
                assert b"Cups" in html.read()
            assert "forward-bounty-search" in action(left,"workspace")["capabilities"]
            assert action(right,"profiles")["items"]==[]
            first=action(left,"publish-profile",name="Ada",description="Proofs and notes",revision=0)
            assert first["id"]==alice and action(right,"profiles")["items"]==[first]
            cli(r,"sync",alice)
            updated=action(left,"publish-profile",name="Ada L.",description="Updated bio",revision=1)
            assert updated["revision"]==2 and action(right,"profiles")["items"]==[updated]
            assert action(right,"workspace")["profile"] is None
            for name,revision in [(" ",2),("stale edit",1)]:
                try:
                    action(left,"publish-profile",name=name,description="",revision=revision)
                except HTTPError as e:
                    assert e.code==400
                else:
                    raise AssertionError("invalid profile edit accepted")
            found = action(left,"search",text="True")
            assert [i["id"] for i in found["items"]] == [bid] and found["nodes"] == 3
            assert not action(left,"search",text="unrelated")["items"]
            assert action(right,"workspace")["requests"][0]["id"] == bid
            note = "# Personal note\n\n$x^2$"
            (b / "example.md").write_text(note)
            catalog = action(right,"notes")
            assert "example.md" in catalog["project"] and not catalog["published"]
            assert action(left,"notes")["published"] == []
            h = hashlib.sha256(note.encode()).hexdigest()
            action(right,"register-note",path="example.md",hash=h,capability="serve-objects")
            entry = action(left,"notes")["published"][0]
            assert entry["owner"] == bob and entry["capability"] == "serve-objects"
            assert action(left,"published-note",**entry) == note
            gid = action(left,"create",name="Algebra",members=[bob])
            g = group(left,gid)
            assert not g["committed"]
            try:
                action(mid,"join",invite=g["invite"])
            except HTTPError as e:
                assert e.code == 400
            else:
                raise AssertionError("nonmember joined")
            assert action(right,"join",invite=g["invite"]) == gid
            assert group(left,gid)["committed"] and group(right,gid)["committed"]
            task = append(left,gid,kind="task",description="Attest attendance",goal="Unit",
                          required=[alice,bob],reward=5,parents=[gid])
            action(left,"refresh",gid=gid)
            action(right,"approve",gid=gid,event=task)
            action(right,"refresh",gid=gid)
            def results(url):
                return [i["id"] for i in action(url,"search",text="attendance")["items"]]
            assert results(left)==[task] and not results(mid)
            pub = append(left,gid,kind="publish-task",parents=[task])
            action(left,"refresh",gid=gid)
            assert not results(mid)
            action(right,"approve",gid=gid,event=pub)
            action(right,"refresh",gid=gid)
            assert results(mid)==[task]
            for url, term in [(mid,"Unit.unit"),(left,"True.intro")]:
                try:
                    append(url,gid,kind="proof",term=term,parents=[task])
                except HTTPError as e:
                    assert e.code==400
                else:
                    raise AssertionError("invalid submission accepted")
            proof = append(right,gid,kind="proof",term="Unit.unit",parents=[task])
            append(left,gid,kind="proof",term="Unit.unit",parents=[task])
            action(right,"refresh",gid=gid)
            assert results(mid)==[task]
            assert group(left,gid)["points"]["total"]=="0"
            action(left,"approve",gid=gid,event=proof)
            action(left,"refresh",gid=gid)
            assert not results(mid) and group(left,gid)["tasks"][0]["closed"]
            def points(url):
                return group(url,gid)["points"]
            assert points(left)==points(right)
            assert points(left)["members"]=={alice:{"points":"0","percent":0},bob:{"points":"5","percent":100}}
            assert points(left)["entries"][0]["proof"]==proof
            for amounts in [{router:2},{bob:-1},{alice:True},{}]:
                try:
                    append(left,gid,kind="allocation",parents=[gid],description="Invalid",amounts=amounts)
                except HTTPError as e:
                    assert e.code==400
                else:
                    raise AssertionError("invalid allocation accepted")
            award=append(left,gid,kind="allocation",parents=[gid],description="Review work",amounts={alice:6,bob:1})
            action(left,"refresh",gid=gid)
            assert points(left)["total"]==points(right)["total"]=="5"
            action(right,"approve",gid=gid,event=award)
            action(right,"refresh",gid=gid)
            action(right,"approve",gid=gid,event=award)
            action(right,"refresh",gid=gid)
            assert points(left)==points(right)
            assert points(left)["total"]=="12" and len(points(left)["entries"])==2
            assert all(b=={"points":"6","percent":50} for b in points(left)["members"].values())
            chat = append(left,gid,kind="module",format="chat",title="Seminar",parents=[gid])
            action(left,"refresh",gid=gid)
            assert not next(e for e in group(right,gid)["events"] if e["id"]==chat)["committed"]
            action(right,"approve",gid=gid,event=chat)
            action(right,"refresh",gid=gid)
            one = append(left,gid,kind="chat",module=chat,text="First branch",parents=[chat])
            two = append(right,gid,kind="chat",module=chat,text="Second branch",parents=[chat])
            action(left,"refresh",gid=gid)
            action(right,"refresh",gid=gid)
            merge = append(left,gid,kind="chat",module=chat,text="Reply to both",parents=[one,two])
            cap = append(left,gid,kind="module",format="capability",title="Group search",parents=[gid])
            action(left,"refresh",gid=gid)
            action(right,"approve",gid=gid,event=cap)
            action(right,"refresh",gid=gid)
            change = append(left,gid,kind="capability",module=cap,text="Search published notes",parents=[cap])
            action(left,"refresh",gid=gid)
            assert not next(e for e in group(right,gid)["events"] if e["id"]==change)["committed"]
            action(right,"approve",gid=gid,event=change)
            action(right,"refresh",gid=gid)
            doc = append(left,gid,kind="module",format="markdown",title="Notes",capability=cap,parents=[gid,cap])
            action(left,"refresh",gid=gid)
            action(right,"approve",gid=gid,event=doc)
            action(right,"refresh",gid=gid)
            rev = append(right,gid,kind="markdown",publish=True,module=doc,text="# Identity\n\n$$a^2+b^2=c^2$$",parents=[doc])
            action(right,"refresh",gid=gid)
            action(left,"refresh",gid=gid)
            pending = next(e for e in group(left,gid)["events"] if e["id"] == rev)
            assert not pending["committed"] and pending["signers"] == [bob]
            assert not any(n.get("group")==gid for n in action(mid,"notes")["published"])
            action(left,"approve",gid=gid,event=rev)
            action(left,"refresh",gid=gid)
            for endpoint in (left,right):
                events={x["id"]:x for x in group(endpoint,gid)["events"]}
                assert events[merge]["parents"]==[one,two] and events[merge]["votes"]==2
                assert events[rev]["committed"] and "$$" in events[rev]["text"]
            entry = next(n for n in action(mid,"notes")["published"] if n.get("child")==doc)
            assert entry["group"] == gid and action(mid,"published-note",**entry).startswith("# Identity")
            seed = append(left,gid,kind="seed",title="Peer note",source=bob,object=h,parents=[gid])
            pin = "cap-seeds/"+gid+"/"+seed+"/object"
            action(left,"refresh",gid=gid)
            assert pin not in action(left,"workspace")["objects"]
            action(right,"approve",gid=gid,event=seed)
            action(left,"refresh",gid=gid)
            assert action(left,"workspace")["objects"][pin] == h
            off = append(right,gid,kind="unseed",parents=[seed])
            action(right,"refresh",gid=gid)
            assert pin in action(left,"workspace")["objects"]
            action(left,"approve",gid=gid,event=off)
            action(left,"refresh",gid=gid)
            assert all(pin not in action(u,"workspace")["objects"] for u in (left,right))
            cli(a,"export","backup")
            restored=Path(tmp)/"restore"
            restored.mkdir()
            cli(restored,"import",str(a/"backup"))
            with server(restored,"default",sync_cups=True) as recovered:
                assert group(recovered,gid)==group(left,gid)
                assert action(recovered,"workspace")["profile"]==updated
            assert all(g["service"] and g["members"]==[router] for g in action(mid,"workspace")["groups"])
    print("Passed multi-hop search, membership, unanimous DAG replication, Markdown revisions and restore.")


if __name__=="__main__":
    test_workspace()
