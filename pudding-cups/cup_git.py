"""Git's smart transport for charter-addressed cup repositories."""
import base64
import functools
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

import pudding_cups
import groups
from pudding_cups import DIGEST, database, identity_id, pack, require

OID = re.compile(r"[0-9a-f]{40}")
BRANCH = re.compile(r"refs/heads/proposals/[A-Za-z0-9_-]{1,80}")
# Each reviewed pack travels as one encrypted group event.
MAX_PACK = 1024 * 1024
FIXED = {"GIT_AUTHOR_NAME":"Pudding Cups","GIT_COMMITTER_NAME":"Pudding Cups","GIT_AUTHOR_EMAIL":"cup@pudding-cups.local",
         "GIT_COMMITTER_EMAIL":"cup@pudding-cups.local","GIT_AUTHOR_DATE":"2000-01-01T00:00:00Z",
         "GIT_COMMITTER_DATE":"2000-01-01T00:00:00Z"}


def env():
    return dict({k:v for k,v in os.environ.items() if not k.startswith("GIT_")},**FIXED,
                GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL=os.devnull,GIT_TERMINAL_PROMPT="0")


def cmd(repo,*args,data=None):
    p=subprocess.run(["git","-C",str(repo),*args],input=data,capture_output=True,env=env(),timeout=40)
    require(p.returncode==0,p.stderr.decode(errors="replace")[:500] or "Git operation failed")
    return p.stdout


def make_bare(repo):
    cmd(repo,"init","--bare","--template=","--initial-branch=main","--object-format=sha1","-q")


def commit(repo,tree,message,parents=()):
    args=["commit-tree",tree]
    for parent in dict.fromkeys(parents):
        args.extend(("-p",parent))
    return cmd(repo,*args,data=message.encode()).decode().strip()


def genesis(repo,gid):
    tree=cmd(repo,"mktree",data=b"").decode().strip()
    return commit(repo,tree,"Pudding Cups cup "+gid+"\n")


def main_event(state):
    changes={i:e["body"] for i,e in state["events"].items() if e["body"]["kind"]=="git-change"
             and groups.committed(state,i)}
    parents={b["parents"][0] for b in changes.values()}
    heads=sorted(set(changes)-parents)
    require(len(heads)<=1,"conflicting certified Git heads")
    return (heads[0],changes[heads[0]]) if heads else (None,None)


def unpack(repo,b):
    raw=base64.b64decode(b["pack"],validate=True)
    require(0<len(raw)<=MAX_PACK,"Git pack exceeds 1 MiB")
    cmd(repo,"index-pack","--strict","--stdin",data=raw)
    require(cmd(repo,"cat-file","-t",b["commit"]).strip()==b"commit","expected a Git commit")
    if not b.get("initial"):
        cmd(repo,"merge-base","--is-ancestor",b["base"],b["commit"])


def preview(raw):
    text=raw[:64000].decode(errors="replace")
    return text+("\n[Preview truncated. Fetch the commit to review the full diff.]" if len(raw)>64000 else "")


@functools.lru_cache(maxsize=8)
def inspect_pack(base,tip,encoded,initial=False):
    require(OID.fullmatch(base) and OID.fullmatch(tip) and base!=tip and len(encoded)<=MAX_PACK*4//3+4,
            "invalid Git change")
    with tempfile.TemporaryDirectory() as repo:
        make_bare(repo)
        unpack(repo,{"base":base,"commit":tip,"pack":encoded,"initial":initial})
        before=cmd(repo,"mktree",data=b"").decode().strip() if initial else base
        return preview(cmd(repo,"diff","--no-ext-diff","--no-textconv",before,tip))


@functools.lru_cache(maxsize=64)
def root_commit(gid):
    with tempfile.TemporaryDirectory() as repo:
        make_bare(repo)
        return genesis(repo,gid)


def validate(state,gid,b,signing):
    parent=b["parents"][0]
    if b["kind"]=="git-public":
        require(state["events"].get(parent,{}).get("body",{}).get("kind")=="git-change","expected a Git change")
        require(b["commit"]==state["events"][parent]["body"]["commit"],"wrong publication commit")
        return
    require(BRANCH.fullmatch(b["ref"]),"push to a named proposals branch")
    previous=state["events"].get(parent,{}).get("body",{})
    require(b["base"]==(root_commit(gid) if parent==gid else previous.get("commit")),"wrong Git base")
    inspect_pack(b["base"],b["commit"],b["pack"],parent==gid)
    if signing:
        require(not any(e["body"]["kind"]=="git-change" and e["body"]["ref"]==b["ref"] and e["body"]!=b for e in state["events"].values()),"proposal branch name already in use")
        require((main_event(state)[0] or gid)==parent,"approved branch moved; rebase the proposal")
        # A signer may authorize only one successor of the same approved branch tip.
        for i,e in state["events"].items():
            x=e["body"]
            if x["kind"]=="git-change" and x["parents"]==b["parents"] and x!=b:
                require(signing not in state["votes"].get(i,{}),"already signed a competing Git proposal")


def projection(repo,gid,state):
    """Materialize signed application events as Git commits with their actual DAG parents."""
    from graphlib import TopologicalSorter
    root=genesis(repo,gid)
    events=state["events"]
    marks={}
    objects=[]
    graph={i:[p for p in e["body"]["parents"]+e["body"].get("uses",[]) if p in events] for i,e in sorted(events.items())}
    cp=state.get("checkpoint")
    if cp:
        blob=cmd(repo,"hash-object","-w","--stdin",data=pack(cp)).strip()
        tree=cmd(repo,"mktree",data=b"100644 blob "+blob+b"\tcheckpoint.json\n").decode().strip()
        root=commit(repo,tree,"Checkpoint "+groups.hashed(cp["proposal"])+"\n",[root])
    for eid in TopologicalSorter(graph).static_order():
        event=events[eid]
        body=event["body"]
        parents=[marks[p] for p in graph[eid]] or [root]
        # Use the same path across revisions so git show presents a content diff.
        files={"event.json":(json.dumps(event,sort_keys=True,indent=2)+"\n").encode()}
        if "text" in body:files["content.md"]=body["text"].encode()
        if "term" in body:files["proof.lean"]=body["term"].encode()
        if "goal" in body:files["goal.lean"]=body["goal"].encode()
        rows=[]
        for path,raw in files.items():
            blob=cmd(repo,"hash-object","-w","--stdin",data=raw).strip()
            rows.append(b"100644 blob "+blob+b"\t"+path.encode()+b"\n")
            if path=="event.json" and groups.committed(state,eid):
                objects.append(b"100644 blob "+blob+b"\t"+eid.encode()+b".json\n")
        tree=cmd(repo,"mktree",data=b"".join(rows)).decode().strip()
        marks[eid]=commit(repo,tree,body["kind"]+" "+eid+"\n",parents)
        ns="events" if groups.committed(state,eid) else "reviews"
        cmd(repo,"update-ref","refs/heads/"+ns+"/"+eid,marks[eid])
    objects_tree=cmd(repo,"mktree",data=b"".join(objects)).strip()
    charter_blob=cmd(repo,"hash-object","-w","--stdin",data=pack(state["charter"])).strip()
    tree=cmd(repo,"mktree",data=b"040000 tree "+objects_tree+b"\tobjects\n100644 blob "+charter_blob+b"\tcharter.json\n").decode().strip()
    approved={i for i in marks if groups.committed(state,i)}
    parents={p for i in approved for p in graph[i]}
    heads=[marks[i] for i in sorted(approved-parents)]
    state_tip=commit(repo,tree,"Certified cup state\n",heads or [root])
    cmd(repo,"update-ref","refs/heads/cup",state_tip)
    return marks


def pack_git(repo,tip):
    raw=cmd(repo,"pack-objects","--stdout","--revs",data=(tip+"\n").encode())
    require(len(raw)<=MAX_PACK,"Git pack exceeds 1 MiB")
    return base64.b64encode(raw).decode()


def propose(repo,gid,uid,tip,ref):
    with database() as db:
        user=db.execute("SELECT * FROM users WHERE id=?",(uid,)).fetchone()
        state=groups.read(db,uid,gid)
    require(state and OID.fullmatch(tip) and BRANCH.fullmatch(ref),"push a commit to refs/heads/proposals/<name>")
    parent,head=main_event(state)
    base=head["commit"] if head else root_commit(gid)
    return groups.append(user,gid,dict(kind="git-change",parents=[parent or gid],ref=ref,
                        base=base,commit=tip,pack=pack_git(repo,tip)))


def hook(repo,gid,uid):
    # receive-pack puts new objects in quarantine; the helper owns this temporary bare repo.
    changes=sys.stdin.read().splitlines()
    require(len(changes)==1,"push one proposal at a time")
    old,new,ref=changes[0].split()
    require(old=="0"*40 and BRANCH.fullmatch(ref) and OID.fullmatch(new) and new!="0"*40,
            "create a fresh refs/heads/proposals/<name>; main moves after approval")
    # Import only the reachable graph into another private repository for validation.
    with tempfile.TemporaryDirectory() as review:
        make_bare(review)
        p=subprocess.run(["git","pack-objects","--stdout","--revs"],input=(new+"\n").encode(),
                         stdout=subprocess.PIPE,timeout=40,check=True)
        require(len(p.stdout)<=MAX_PACK,"Git pack exceeds 1 MiB")
        cmd(review,"index-pack","--strict","--stdin",data=p.stdout)
        eid=propose(review,gid,uid,new,ref)
        print("Pudding Cups proposal "+eid+" recorded",file=sys.stderr)


def public_offer(state,gid):
    approved=[(e["body"].get("tick",0),i) for i,e in state["events"].items()
              if e["body"]["kind"]=="git-public" and groups.committed(state,i)]
    if not approved:
        return None
    _,eid=max(approved)
    event=state["events"][eid]
    b=state["events"][event["body"]["parents"][0]]["body"]
    with tempfile.TemporaryDirectory() as repo:
        make_bare(repo)
        unpack(repo,dict(b,initial=b["parents"]==[gid]))
        encoded=pack_git(repo,b["commit"])
    return {"charter":state["charter"],"event":event,"votes":state["votes"][eid],"pack":encoded}


def verify_offer(gid,offer):
    charter,event=offer["charter"],offer["event"]
    roster=charter["body"]["members"]
    require(groups.hashed(charter)==gid and groups.signer("charter",charter) in roster and
            0<len(roster)<=8 and sorted(set(roster))==roster,"invalid cup charter")
    b=event["body"]
    require(b["group"]==gid and b["kind"]=="git-public" and b["review"]=="explicit-v1" and
            groups.signer("event",event) in roster and set(offer["votes"])==set(roster),"invalid public Git ref")
    eid=groups.hashed(event)
    for uid,v in offer["votes"].items():
        require(groups.signer("approval",v)==uid and v["body"]["event"]==eid and v["body"]["group"]==gid,
                "missing Git publication approval")
    return (b["tick"],eid),{"base":root_commit(gid),"commit":b["commit"],"pack":offer["pack"],"initial":True}


def advertise(db,uid,gid,state):
    approved=[(e["body"].get("tick",0),i) for i,e in state["events"].items()
              if e["body"]["kind"]=="git-public" and groups.committed(state,i)]
    if not approved:return
    eid=max(approved)[1]
    prefix="cup-git/"+gid+"/"
    path=prefix+eid+".json"
    if db.execute("SELECT 1 FROM files WHERE owner=? AND path=?",(uid,path)).fetchone():return
    offer=public_offer(state,gid)
    db.execute("DELETE FROM files WHERE owner=? AND path LIKE ?",(uid,prefix+"%"))
    pudding_cups.store(db,uid,path,pack(offer))


def cached_offer(db,uid,gid):
    prefix="cup-git/"+gid+"/"
    candidates=[]
    for row in db.execute("SELECT data FROM files JOIN objects USING(hash) WHERE owner=? AND "
                          "(path GLOB ? OR path GLOB ?)",(uid,prefix+"*.json","seeds/*/"+prefix+"*.json")):
        try:
            offer=json.loads(row[0])
            rank,_=verify_offer(gid,offer)
            candidates.append((rank,offer))
        except pudding_cups.PEER_ERRORS:
            continue
    return max(candidates,key=lambda p:p[0])[1] if candidates else None


def serve(address):
    import clients
    gid,scoped,account=address.partition("/")
    require(DIGEST.fullmatch(gid),"expected a cup charter fingerprint")
    with database() as db:
        if scoped:
            require(DIGEST.fullmatch(account),"expected a member account fingerprint")
            user=db.execute("SELECT * FROM users WHERE id=?",(account,)).fetchone()
            require(user,"member account is not available in this Pudding Cups project")
        else:
            user=pudding_cups.resolve_identity(db,os.environ.get("PUDDING_CUPS_IDENTITY"))
        uid=user["id"]
        state=groups.read(db,uid,gid)
        require(not scoped or state,"this account has not joined the cup")
    for line in sys.stdin.buffer:
        command=line.strip()
        if command==b"capabilities":
            print("connect\n",flush=True)
            continue
        if not command:return
        require(command in (b"connect git-upload-pack",b"connect git-receive-pack"),"unsupported Git service")
        write=command.endswith(b"receive-pack")
        require(not write or state,"only members may propose changes")
        with tempfile.TemporaryDirectory() as repo:
            make_bare(repo)
            if state:
                root=genesis(repo,gid)
                _,head=main_event(state)
                for eid,e in state["events"].items():
                    b=e["body"]
                    if b["kind"]=="git-change":
                        unpack(repo,dict(b,initial=b["parents"]==[gid]))
                        cmd(repo,"update-ref",b["ref"],b["commit"])
                tip=head["commit"] if head else root
                if not write:projection(repo,gid,state)
            else:
                url=os.environ.get("PUDDING_CUPS_NODE","http://127.0.0.1:7331")
                require(clients.existing(url,user),"start the local node or set PUDDING_CUPS_NODE to its loopback URL")
                b=clients.request(url,"public-git",gid=gid)
                unpack(repo,b)
                tip=b["commit"]
            cmd(repo,"update-ref","refs/heads/main",tip)
            if write:
                path=Path(repo)/"hooks"/"pre-receive"
                path.parent.mkdir(exist_ok=True)
                args=[sys.executable,str(Path(__file__).resolve()),str(pudding_cups.ROOT),repo,gid,uid]
                path.write_text("#!/bin/sh\nexec "+" ".join(shlex.quote(x) for x in args)+"\n")
                path.chmod(0o700)
            print("",flush=True)
            subprocess.run(["git","receive-pack" if write else "upload-pack",repo],env=env(),check=True)
        return


if __name__=="__main__":
    import cup_git
    pudding_cups.ROOT=Path(sys.argv[1])
    pudding_cups.STATE=pudding_cups.state_dir(pudding_cups.ROOT)
    try:
        cup_git.hook(*sys.argv[2:])
    except Exception as error:
        sys.exit(str(error))


def draft_diff(before,after):
    """Use the event projection's content paths for an unsigned change."""
    with tempfile.TemporaryDirectory() as repo:
        make_bare(repo)
        def tree(files):
            rows=[]
            for name,text in files.items():
                blob=cmd(repo,"hash-object","-w","--stdin",data=text.encode()).strip()
                rows.append(b"100644 blob "+blob+b"\t"+name.encode()+b"\n")
            return cmd(repo,"mktree",data=b"".join(rows)).decode().strip()
        return preview(cmd(repo,"diff","--no-ext-diff","--no-textconv",tree(before),tree(after)))


def prepare_files(state,gid,files,stage=False,preview_only=False):
    """Apply immutable file snapshots to the current approved tree in an isolated index."""
    parent,head=main_event(state)
    with tempfile.TemporaryDirectory() as repo:
        make_bare(repo)
        base=genesis(repo,gid)
        if head:
            unpack(repo,dict(head,initial=head["parents"]==[gid]))
            base=head["commit"]
        cmd(repo,"read-tree",base)
        for item in files:
            path=pudding_cups.file_name(item["path"])
            entry=cmd(repo,"--literal-pathspecs","ls-tree",base,"--",path).decode().partition("\t")[0]
            require(not entry or entry.startswith(("100644 blob ","100755 blob ")),"expected a regular file")
            if stage:item["previous"]=entry
            require(entry==item["previous"],"file changed in this cup; restage "+path)
            blob=cmd(repo,"hash-object","-w","--stdin",data=base64.b64decode(item["data"],validate=True)).decode().strip()
            require(not entry.endswith(" "+blob),"file already matches the approved version: "+path)
            mode=entry.split()[0] if entry else "100644"
            cmd(repo,"update-index","--add","--cacheinfo",mode,blob,path)
        if stage:return
        if preview_only:return preview(cmd(repo,"diff","--cached","--no-ext-diff","--no-textconv",base))
        tree=cmd(repo,"write-tree").decode().strip()
        tip=commit(repo,tree,"Update "+", ".join(f["path"] for f in files)+"\n",[base])
        return dict(kind="git-change",parents=[parent or gid],ref="refs/heads/proposals/files-"+tip,
                    base=base,commit=tip,pack=pack_git(repo,tip))
