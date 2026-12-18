"""Append-only group replicas with unanimous certificates and immutable DAG edges."""
import functools
import json
import secrets
import bounties
import history
from pudding_cups import DIGEST, database, digest, identity_id, pack, require, signed, verify_signature

MAX_PARENTS = 128
MAX_BODY = 12000


def sign(user, namespace, **fields):
    return signed(user, "pudding-cups.groups.v1." + namespace, dict(fields, key=user["pub"]))


@functools.lru_cache(maxsize=4096)
def authenticate(kind, encoded):
    env = json.loads(encoded)
    body = env["body"]
    uid = identity_id(body["key"])
    verify_signature(body, env["signature"], uid, "pudding-cups.groups.v1." + kind)
    return uid


def signer(kind, env):
    return authenticate(kind, pack(env))


def hashed(value):
    return digest(pack(value))


def label(text, limit=100):
    require(isinstance(text, str) and text.strip() and len(text) <= limit, "invalid text")
    return text


def read(db, owner, gid):
    row = db.execute("SELECT state FROM replicas WHERE owner=? AND gid=?", (owner, gid)).fetchone()
    return json.loads(row[0]) if row else None


def committed(state, eid):
    return len(state["votes"].get(eid, {})) == len(state["charter"]["body"]["members"])


def parents_valid(state, body, gid, *, signing=False, certified_task=False):
    parents = body["parents"]
    require(isinstance(parents, list) and 0 < len(parents) <= MAX_PARENTS and
            len(set(parents)) == len(parents), "invalid DAG parents")
    kind = body["kind"]
    fields = {"parents", "kind", "group", "nonce", "key"}
    if "serial" in body:
        require(type(body["serial"]) is int and 0<body["serial"]<2**63 and type(body.get("tick")) is int
                and body["tick"]>0,"invalid event position")
        fields.update(("serial","tick"))
    if kind in ("git-change","git-public"):
        import cup_git
        extra={"ref","commit","base","pack"} if kind=="git-change" else {"commit"}
        require(body.get("review")=="explicit-v1" and set(body)<=fields|extra|{"review"}
                and len(parents)==1 and committed(state,parents[0]),"invalid Git proposal")
        cup_git.validate(state,gid,body,signing)
        return
    if kind == "subcup":
        require(set(body) <= fields | {"review","charter","title"} and body.get("review") == "explicit-v1"
                and len(parents) == 1, "invalid sub-cup proposal")
        child = body["charter"]
        header = child["body"]
        founder = signer("charter",child)
        validate_subcup(state,gid,parents[0],header["name"],header["members"])
        require(header.get("origin") == {"cup":gid,"anchor":parents[0]} and
                header["name"] == body["title"] and "service" not in header and
                header["members"] == sorted(set(header["members"])) and founder in header["members"] and
                header["key"] == body.get("key",header["key"]), "invalid child charter")
        return
    if kind == "profile":
        require(body.get("review")=="explicit-v1" and set(body)<=fields|{"review","title","description"}
                and parents==[gid] and committed(state,gid),"invalid cup profile")
        label(body["title"],80)
        require(isinstance(body["description"],str) and len(body["description"])<=2000,"invalid description")
        return
    if kind == "allocation":
        require(body.get("review") == "explicit-v1" and parents == [gid] and committed(state, gid)
                and set(body) <= fields | {"review", "amounts", "description"}, "invalid point allocation")
        amounts = body["amounts"]
        members = state["charter"]["body"]["members"]
        require(isinstance(amounts, dict) and amounts and set(amounts) <= set(members),
                "choose at least one cup member")
        require(all(type(n) is int and 0 < n < 2**53 for n in amounts.values()),
                "allocations must be positive whole points up to 9007199254740991")
        label(body["description"], 1000)
        return
    if kind=="reference":
        require(body.get("review")=="explicit-v1" and set(body)<=fields|{"review","title"}
                and len(parents)==2 and all(p==gid or p in state["events"] for p in parents)
                and all(committed(state,p) for p in parents),"invalid reference")
        label(body["title"])
        parent,target=parents
        require(target!=gid and state["events"][target]["body"]["kind"]!="reference" and
                (parent==gid or state["events"][parent]["body"]["kind"]!="reference"),"invalid reference endpoints")
        require(bounties.IDENT.fullmatch(body["title"]) and body["title"] not in bounties.RESERVED,"use a Lean variable name")
        if signing:
            require(not reaches(state,target,parent),"reference would introduce a cycle")
            require(not any(e["body"]["parents"][0]==parent and e["body"]["title"]==body["title"]
                    and e["body"]!=body for e in state["events"].values() if e["body"]["kind"]=="reference"),
                    "name already exists in this folder")
        return
    if kind=="binding":
        require(body.get("review")=="explicit-v1" and len(parents)==1 and committed(state,parents[0])
                and set(body)<=fields|{"title","goal","term","review"},"invalid typed object")
        label(body["title"])
        bounties.check(body["goal"],body.get("term"))
        return
    if kind in ("task", "publish-task", "proof"):
        extra = {"task": {"description", "goal", "required", "reward", "env"},
                 "publish-task": set(), "proof": {"term","uses"}}[kind]
        require(body.get("review") == "explicit-v1" and set(body) <= fields | extra | {"review"}
                and len(parents) == 1 and (committed(state, parents[0]) or certified_task), "invalid task proposal")
        if kind == "task":
            require(certified_task or parents == [gid] or state["events"].get(parents[0],{}).get("body",{}).get("kind")=="task", "subtask needs a task parent")
            label(body["description"], 1000)
            label(body["goal"], 2000)
            required = body["required"]
            require(isinstance(required, list) and required and len(set(required)) == len(required)
                    and set(required) <= set(state["charter"]["body"]["members"]), "select required members")
            require(type(body["reward"]) is int and 0 <= body["reward"] < 2**53, "invalid reward")
            require(body["env"] == bounties.checker()[1], "incompatible task environment")
            bounties.check(body["goal"])
        else:
            task = state["events"].get(parents[0], {}).get("body", {})
            require(task.get("kind") == "task", "expected a cup task")
            if kind == "proof":
                label(body["term"], 4000)
                definitions,aliases=lean_refs(state,body)
                bounties.check(task["goal"],body["term"],definitions=definitions,aliases=aliases)
        return
    if kind == "seed":
        require(set(body) <= fields | {"review","object","source","title"} and parents == [gid] and
                DIGEST.fullmatch(body["object"]) and DIGEST.fullmatch(body["source"]), "invalid seed authorization")
        label(body["title"], 1024)
        require(committed(state,gid), "group is pending")
        return
    if kind == "unseed":
        require(set(body) <= fields | {"review"} and len(parents) == 1 and committed(state,parents[0]), "invalid withdrawal")
        target = state["events"].get(parents[0], {}).get("body", {})
        require(target.get("kind") == "seed" or (target.get("kind") == "markdown" and target.get("publish") is True),
                "expected a seed authorization")
        return
    if kind == "markdown" and "publish" in body:
        require(body["publish"] is True, "invalid publication")
        fields.add("publish")
    if kind == "module":
        fields.update(("format", "title"))
        if "capability" in body:
            fields.add("capability")
            cap = state["events"].get(body["capability"], {}).get("body", {})
            require(body["format"] == "markdown" and cap.get("format") == "capability" and committed(state, body["capability"]), "unknown group capability")
        if body["format"] == "package":
            fields.add("reference")
    else:
        fields.update(("module", "text"))
    if "review" in body:
        require(body["review"] == "explicit-v1" and kind != "chat", "invalid review policy")
        fields.add("review")
    require(set(body) <= fields, "unexpected event fields")
    if kind == "module":
        label(body["title"])
        require(body["format"] in ("chat", "markdown", "package", "capability") and parents == ([gid, body["capability"]] if "capability" in body else [gid]), "invalid module")
        if body["format"] == "package":
            label(body["reference"], 250)
            require(body["reference"].startswith("cups://"), "expected a Pudding Cups package reference")
    else:
        require(kind in ("chat", "markdown", "capability"), "invalid event kind")
        label(body["text"], MAX_BODY)
        require(len(body["text"].encode()) <= MAX_BODY, "content exceeds 12,000 UTF-8 bytes")
        module = state["events"].get(body["module"], {}).get("body", {})
        require(module.get("kind") == "module" and module["format"] == kind, "wrong module type")
        for p in parents:
            previous = state["events"].get(p, {}).get("body", {})
            require(p == body["module"] or previous.get("module") == body["module"],
                    "parent belongs to another module")
    require(all(committed(state, p) for p in parents), "parents need unanimous certificates")


def lean_refs(state,proof):
    definitions={}
    def aliases_for(b,depth):
        uses=b.get("uses",[])
        require(isinstance(uses,list) and len(uses)<=32 and depth<=32,"too many bindings")
        aliases=[]
        for rid in uses:
            ref=state["events"].get(rid,{}).get("body",{})
            require(ref.get("kind")=="reference" and committed(state,rid) and
                    ref["parents"][0]==b["parents"][0],"unknown binding in this task")
            i=ref["parents"][1]
            target=state["events"][i]["body"]
            require(target["kind"] in ("task","binding","proof"),"reference has no Lean value")
            if i not in definitions:
                deps=aliases_for(target,depth+1) if target["kind"]=="proof" else ()
                goal=(state["events"][target["parents"][0]]["body"]["goal"]
                      if target["kind"]=="proof" else target["goal"])
                definitions[i]=(i,goal,target.get("term"),deps)
                require(len(definitions)<=128,"too many transitive Lean bindings")
            aliases.append((ref["title"],i))
        require(len({name for name,_ in aliases})==len(aliases),"ambiguous binding name")
        return tuple(aliases)
    aliases=aliases_for(proof,0)
    return tuple(definitions.values()),aliases


def reaches(state,start,end):
    edges={}
    for e in state["events"].values():
        b=e["body"]
        if b["kind"]=="reference":
            p,t=b["parents"]
            edges.setdefault(p,[]).append(t)
    for i,e in state["events"].items():
        if e["body"]["kind"]!="reference":
            for p in e["body"]["parents"]: edges.setdefault(p,[]).append(i)
    pending=[start]
    seen=set()
    while pending:
        i=pending.pop()
        if i==end:return True
        if i not in seen:
            seen.add(i)
            pending.extend(edges.get(i,[]))
    return False


def other_paid_proof(state, body, eid=None):
    if body.get("kind") != "proof":
        return False
    task_id = body["parents"][0]
    return state["events"][task_id]["body"]["reward"] > 0 and any(
        key != eid and event["body"]["kind"] == "proof" and event["body"]["parents"] == [task_id]
        and committed(state, key) for key, event in state["events"].items())


def merge(db, user, gid, incoming, joining=False, approval=None, keep=history.WINDOW):
    charter = incoming["charter"]
    require(hashed(charter) == gid, "group invitation hash mismatch")
    founder = signer("charter", charter)
    members = charter["body"]["members"]
    label(charter["body"]["name"])
    require(isinstance(members, list) and 1 <= len(members) <= 8 and members == sorted(set(members))
            and all(DIGEST.fullmatch(m) for m in members) and founder in members and user["id"] in members,
            "identity is outside the group roster")
    if "origin" in charter["body"]:
        origin = charter["body"]["origin"]
        require(isinstance(origin,dict) and set(origin)=={"cup","anchor"} and
                all(isinstance(i,str) and DIGEST.fullmatch(i) for i in origin.values()),"invalid sub-cup origin")
    if "service" in charter["body"]:
        require(members == [founder] and charter["body"]["service"] == charter["body"]["name"],
                "invalid service charter")
    state = read(db, user["id"], gid)
    require(state or joining, "join this group locally first")
    state = state or {"charter": charter, "events": {}, "votes": {}}
    before = pack(state)
    events = incoming["events"]
    history.install(state,gid,incoming.get("checkpoint"),db,user)
    history.accept_veto(state,gid,incoming.get("veto"))
    # Every honest voter persists its own signature and the complete validated event atomically.
    def vote(eid):
        body = state["events"][eid]["body"] if eid != gid else {}
        namespace = "approval" if body.get("review") == "explicit-v1" else "vote"
        votes = state["votes"].setdefault(eid, {})
        for voter, env in incoming["votes"].get(eid, {}).items():
            if voter in votes:
                continue
            require(voter in members and signer(namespace, env) == voter and
                    env["body"]["group"] == gid and env["body"]["event"] == eid, "invalid member vote")
            votes[voter] = env
        automatic = eid == gid or body.get("kind") == "chat"
        if body.get("kind") == "proof":
            required = state["events"][body["parents"][0]]["body"]["required"]
            automatic = user["id"] not in required
        if user["id"] not in votes and (automatic or eid == approval):
            if body.get("kind") in ("reference","git-change"):
                parents_valid(state,body,gid,signing=user["id"])
            if other_paid_proof(state, body, eid):
                require(eid != approval, "another proof has already earned this bounty")
                return
            votes[user["id"]] = sign(user, namespace, group=gid, event=eid)
    vote(gid)
    cp=history.body(state)
    live=set(cp.get("live",[]))
    pending={i:e for i,e in events.items() if not cp or i in live or
             e["body"].get("serial",0)>cp["cut"].get(history.author(e),0)}
    while pending:
        count = len(pending)
        for eid, event in list(pending.items()):
            if eid not in state["events"]:
                if eid in live and any(p in pending for p in event["body"]["parents"]+event["body"].get("uses",[])):
                    continue
                require(hashed(event) == eid and signer("event", event) in members, "invalid group event")
                body = event["body"]
                require(body["group"] == gid, "event is from another group")
                require(isinstance(body["parents"], list) and all(isinstance(p, str) and DIGEST.fullmatch(p) for p in body["parents"]), "invalid parent IDs")
                if eid not in live and any(not committed(state, p) for p in body["parents"]+body.get("uses",[])):
                    continue
                if eid not in live:
                    parents_valid(state, body, gid)
                state["events"][eid] = event
            vote(eid)
            del pending[eid]
        require(len(pending) < count, "missing certified parents or cyclic events")
    if incoming.get("candidate"):
        history.ratify(state,gid,user,incoming["candidate"])
    history.candidate(state,gid,user,keep)
    history.ratify(state,gid,user,explicit=keep==0 or (state.get("candidate") and
                   approval==hashed(state["candidate"]["proposal"])))
    candidate=state.get("candidate")
    if candidate and len(candidate["votes"])==len(members):
        history.install(state,gid,candidate,db,user)
    if pack(state) != before:
        import cup_git
        cup_git.advertise(db,user["id"],gid,state)
        reconcile_seeds(db, user["id"], gid, state)
        db.execute("INSERT OR REPLACE INTO replicas VALUES(?,?,?)", (user["id"], gid, pack(state).decode()))
    return state


def validate_subcup(state,gid,anchor,name,members):
    label(name)
    require(state and (anchor == gid or state["events"].get(anchor,{}).get("body",{}).get("kind") == "task")
            and committed(state,anchor), "choose an approved cup or task")
    require(isinstance(members,list) and set(members) <= set(state["charter"]["body"]["members"]),
            "choose sub-cup members from the parent roster")


def create(user, name, members, *, origin=None):
    label(name)
    require(isinstance(members, list), "expected member fingerprints")
    charter = sign(user, "charter", name=name, members=sorted(set(members + [user["id"]])),
                   nonce=secrets.token_hex(16), **({"origin":origin} if origin else {}))
    gid = hashed(charter)
    with database(True) as db:
        merge(db, user, gid, {"charter": charter, "events": {}, "votes": {}}, joining=True)
    return gid


def prepare_event(replica,user,gid,fields):
    # Construct signed author and group fields locally.
    allowed = {"kind", "format", "title", "reference", "module", "text", "parents", "capability", "object", "source", "publish"}
    allowed.update(("description", "goal", "required", "reward", "term", "amounts","uses","ref","commit","base","pack"))
    if fields.get("kind") == "subcup":
        allowed.add("charter")
    if fields.get("kind") == "task":
        fields = dict(fields, env=bounties.checker()[1])
        allowed.add("env")
    require(set(fields) <= allowed, "unexpected event fields")
    if fields["kind"] != "chat":
        fields = dict(fields, review="explicit-v1")
    history.can_extend(replica,user["id"],fields["parents"]+fields.get("uses",[]))
    fields=dict(fields,**history.position(replica,user))
    parents_valid(replica, fields, gid,signing=user["id"])
    require(not other_paid_proof(replica, fields), "this bounty is already paid")
    return fields


def append(user, gid, fields):
    with database(True) as db:
        replica = read(db, user["id"], gid)
        require(replica, "unknown group")
        fields=prepare_event(replica,user,gid,fields)
        event = sign(user, "event", group=gid, nonce=secrets.token_hex(16), **fields)
        eid = hashed(event)
        merge(db, user, gid, {"charter": replica["charter"], "events": {eid: event}, "votes": {}}, approval=eid)
    return eid


def approve(user, gid, eid):
    with database(True) as db:
        state = read(db, user["id"], gid)
        if state and state.get("candidate") and eid==hashed(state["candidate"]["proposal"]):
            merge(db,user,gid,{"charter":state["charter"],"events":{},"votes":{}},approval=eid)
            return
        require(state and eid in state["events"], "unknown proposal")
        event = state["events"][eid]
        require(event["body"]["kind"] != "chat", "chat signatures are automatic")
        merge(db, user, gid, {"charter": state["charter"], "events": {eid: event}, "votes": {}},
              approval=eid)


def tasks(gid, state):
    children = {}
    for eid, envelope in state["events"].items():
        body = envelope["body"]
        if body["kind"] in ("publish-task", "proof"):
            children.setdefault(body["parents"][0], []).append((eid, body))
    for eid, envelope in state["events"].items():
        body = envelope["body"]
        if body["kind"] != "task":
            continue
        related = children.get(eid, [])
        publications = [i for i, e in related if e["kind"] == "publish-task"]
        proofs = [i for i, e in related if e["kind"] == "proof"]
        yield dict(body, id=eid, cup=gid, owner=state["charter"]["body"]["name"],
                   committed=committed(state,eid), closed=any(committed(state,i) for i in proofs),
                   publication=next((i for i in publications if committed(state,i)), None),
                   publishing=bool(publications), proofs=proofs)


def point_ledger(state, tasks):
    balances = dict.fromkeys(state["charter"]["body"]["members"], 0)
    balances.update(history.body(state).get("credit",{}))
    entries = []
    for task in tasks:
        if task["closed"] and task["reward"]:
            # Older or concurrently signed DAG branches may contain two certified proofs.
            # Every replica selects the same one independently of delivery order.
            proof = min(i for i in task["proofs"] if committed(state, i))
            member = identity_id(state["events"][proof]["body"]["key"])
            entries.append(dict(id=task["id"], proof=proof, description=task["description"],
                                kind="bounty", amounts={member:task["reward"]}))
    for eid, envelope in state["events"].items():
        body = envelope["body"]
        if body["kind"] == "allocation" and committed(state, eid):
            entries.append(dict(id=eid, kind="allocation", description=body["description"], amounts=body["amounts"]))
    for entry in entries:
        for member, amount in entry["amounts"].items():
            balances[member] += amount
    total = sum(balances.values())
    # Totals can exceed JavaScript's exact integer range across many awards.
    members = {member: {"points": str(n), "percent": ((10000*n + total//2)//total)/100 if total else 0}
               for member,n in balances.items()}
    return {"total": str(total), "members": members, "entries": sorted(entries,key=lambda e:e["id"])}


def summary(gid, state):
    header = state["charter"]["body"]
    events = [{**event["body"], "author": identity_id(event["body"]["key"]), "id": eid, "committed": committed(state, eid), "votes": len(state["votes"][eid]), "signers": sorted(state["votes"][eid])} for eid, event in state["events"].items()]
    for event in events:
        if event["kind"] == "subcup":
            event["child"] = hashed(event["charter"])
            event["invite"] = event["author"] + "/" + event["child"]
    group_tasks = list(tasks(gid,state))
    profile=max((e for e in events if e["kind"]=="profile" and e["committed"]),
                key=lambda e:(e.get("tick",0),e["id"]),default=None)
    return {"id": gid, "origin":header.get("origin"), "profile":profile, "retention":history.retention(state), "tasks": group_tasks, "points": point_ledger(state,group_tasks), "service": header.get("service"), "seeding": list(active_seeds(state)), "name": profile["title"] if profile else header["name"], "members": header["members"],
            "invite": identity_id(header["key"]) + "/" + gid, "committed": committed(state, gid),
            "votes": len(state["votes"][gid]), "events": [{k:v for k,v in e.items() if k!="pack"} for e in events]}


def active_seeds(state):
    """A stop names one authorization, so concurrent decisions converge by set union."""
    events = {eid: e["body"] for eid, e in state["events"].items() if committed(state, eid)}
    stopped = {e["parents"][0] for e in events.values() if e["kind"] == "unseed"}
    return {eid: e for eid, e in events.items() if eid not in stopped and
            (e["kind"] == "seed" or (e["kind"] == "markdown" and e.get("publish")))}


def reconcile_seeds(db, owner, gid, state):
    from pudding_cups import store
    prefix = "cap-seeds/" + gid + "/"
    previous = {path for (path,) in db.execute(
        "SELECT path FROM files WHERE owner=? AND substr(path,1,?)=?", (owner, len(prefix), prefix))}
    for eid, event in active_seeds(state).items():
        if event["kind"] == "markdown":
            path = prefix + eid + "/note.md"
            if path not in previous:
                store(db, owner, path, event["text"].encode())
        else:
            path = prefix + eid + "/object"
            if path not in previous:
                # Reuse bytes this identity already serves. Other members fetch by digest.
                db.execute("INSERT OR IGNORE INTO files SELECT ?,?,hash FROM files WHERE owner=? AND hash=? LIMIT 1",
                           (owner, path, owner, event["object"]))
        previous.discard(path)
    db.executemany("DELETE FROM files WHERE owner=? AND path=?", [(owner, p) for p in previous])


def service_group(db, user, service):
    # A deterministic charter makes repeated opens and backup restoration idempotent.
    charter = sign(user, "charter", name=service, service=service, members=[user["id"]], nonce="service-v1")
    gid = hashed(charter)
    if not read(db, user["id"], gid):
        merge(db, user, gid, {"charter": charter, "events": {}, "votes": {}}, joining=True)
    return gid
