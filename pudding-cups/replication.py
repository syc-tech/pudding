"""Bounded, encrypted replica exchange. Public mesh messages carry sealed bodies."""
import base64
import functools
from graphlib import TopologicalSorter
import json
import subprocess
import sys

from pudding_cups import DIGEST, database, digest, executable, pack, require
import groups
import history

PAGE = 256 * 1024


def box(mode, key=b"", data=b""):
    exe = executable()
    buf = key + len(data).to_bytes(4,"big") + data if mode else b""
    proc = subprocess.run([exe,"--internal-box",str(mode)],input=buf,capture_output=True,timeout=10)
    require(proc.returncode == 0, "group encryption or authentication failed")
    return proc.stdout


def seal(public, payload):
    require(isinstance(public,str) and DIGEST.fullmatch(public), "invalid recipient encryption key")
    return base64.b64encode(box(1,bytes.fromhex(public),pack(payload))).decode()


def unseal(server, ciphertext):
    return json.loads(box(2,server.box_keys,base64.b64decode(ciphertext,validate=True)))


def pages(state):
    """Archive certificates precede live events, then parents precede children."""
    gid=groups.hashed(state["charter"])
    def blank():
        return {"charter":state["charter"],"events":{},"votes":{gid:state["votes"][gid]}}
    page=blank()
    if "checkpoint" in state: page["checkpoint"]=state["checkpoint"]
    size=len(pack(page))
    events=state["events"]
    graph={i:[p for p in e["body"]["parents"]+e["body"].get("uses",[]) if p in events] for i,e in sorted(events.items())}
    for eid in TopologicalSorter(graph).static_order():
        item=events[eid]
        votes=state["votes"][eid]
        increment=len(pack(item))+len(pack(votes))+160
        if size+increment>PAGE and page["events"]:
            yield page
            page=blank()
            size=len(pack(page))
        page["events"][eid]=item
        page["votes"][eid]=votes
        size+=increment
    if "veto" in state: page["veto"]=state["veto"]
    if "candidate" in state: page["candidate"]=state["candidate"]
    yield page


@functools.lru_cache(maxsize=4)
def snapshot(raw):
    state=json.loads(raw)
    parts=list(pages(state))
    return digest(raw.encode()),parts,[digest(pack(p)) for p in parts]


def receive(server,user,origin,cipher):
    msg=unseal(server,cipher)
    require(msg["sender"]==origin and msg["recipient"]==user["id"],"wrong replica endpoints")
    gid=msg["gid"]
    op=msg["op"]
    if op=="push":
        require(server.sync_cups,"automatic member pushes are disabled; sync from the local workspace")
    with database(op=="push") as db:
        row=db.execute("SELECT state FROM replicas WHERE owner=? AND gid=?",(user["id"],gid)).fetchone()
        require(row and origin in json.loads(row[0])["charter"]["body"]["members"],"group unavailable")
        if op=="push":
            groups.merge(db,user,gid,msg["page"])
            result=True
        else:
            revision,parts,hashes=snapshot(row[0])
            if op=="head":
                result={"revision":revision,"pages":len(parts),"hashes":hashes,"retention":history.retention(json.loads(row[0]))}
            else:
                require(op=="page" and msg["revision"]==revision and type(msg["index"]) is int and
                        0<=msg["index"]<len(parts),"replica changed; retry synchronization")
                result=parts[msg["index"]]
    return seal(msg["reply"],result)


def exchange(server,user,gid,peer,query,joining=False,fetch_join=False):
    keys,_=query(server,user,"replica-key",{},peer)
    if peer not in keys:
        return False
    public=keys[peer]["box"]
    def call(op,**fields):
        payload=dict(fields,op=op,gid=gid,sender=user["id"],recipient=peer,reply=server.box_keys[:32].hex())
        answers,_=query(server,user,"sealed-replica",{"box":seal(public,payload)},peer)
        require(peer in answers,"encrypted member unavailable or replica changed")
        return unseal(server,answers[peer])
    head=call("head")
    if fetch_join:
        parts=[call("page",index=i,revision=head["revision"]) for i in range(head["pages"])]
        require(parts and all(groups.signer("charter",p["charter"])==peer for p in parts),"invalid invitation founder")
        return parts
    with database() as db:
        local=groups.read(db,user["id"],gid)
    if local and history.generation(local)>head["retention"]["generation"]:
        part={"charter":local["charter"],"events":{},"votes":{gid:local["votes"][gid]},"checkpoint":local["checkpoint"]}
        call("push",page=part)
        head=call("head")
    if local and digest(pack(local))==head["revision"]:
        return True
    have={digest(pack(p)) for p in pages(local)} if local else set()
    for index in range(head["pages"]):
        if head["hashes"][index] in have:
            continue
        part=call("page",index=index,revision=head["revision"])
        if joining:
            require(groups.signer("charter",part["charter"])==peer,"invalid invitation founder")
        with database(True) as db:
            local=groups.merge(db,user,gid,part,joining=joining)
    if digest(pack(local))!=head["revision"]:
        remote=set(head["hashes"])
        for part in pages(local):
            if digest(pack(part)) not in remote:
                call("push",page=part)
    return True
