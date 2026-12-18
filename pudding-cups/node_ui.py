"""Local UI API and signed, bounded mesh queries."""
import base64
import os
import concurrent.futures
import functools
import ipaddress
import json
import secrets
import threading
import time
from pathlib import Path
from urllib.parse import urlsplit
import pudding_cups
import bounties
import groups
import cup_git
import replication
import history
from pudding_cups import (CAPS, DIGEST, PEER_ERRORS, database, digest,
                   identity_id, pack, require, seeds, signed, verify_signature)

# Covers a full eight-member replica including votes. All relays enforce the same limit.
MAX_PACKET = 6 * 1024 * 1024
ASSETS = Path(__file__).parent / "ui" if "__file__" in globals() else None


def local_user(server):
    with database() as db:
        return db.execute("SELECT * FROM users WHERE id=?", (server.identity_id,)).fetchone()


def peer_list(server):
    with server.mesh.lock:
        peers = {uid: lease["url"] for uid, lease in server.mesh.leases.items() if lease["expires"] > time.time()}
    with database() as db:
        peers.update(seeds(db, server.identity_id))
    peers.pop(server.identity_id, None)
    return peers


def proof_rows(db, owner, kind):
    return bounties.local_records(db, owner, kind)


PROFILE_PATH = "profiles/current.json"
PROFILE_NS = "pudding-cups.profile.v1"


def profile_fields(name, description):
    require(isinstance(name,str) and 0 < len(name.strip()) <= 80 and name == name.strip()
            and name.isprintable(), "use a display name of 1–80 printable characters")
    require(isinstance(description,str) and len(description) <= 2000 and
            all(c.isprintable() or c in "\n\t" for c in description), "invalid description (maximum 2000 characters)")


@functools.lru_cache(maxsize=512)
def checked_profile(raw, owner):
    env = json.loads(raw)
    body = env["body"]
    profile_fields(body["name"], body["description"])
    require(type(body["revision"]) is int and 0 < body["revision"] < 2**53, "invalid profile revision")
    verify_signature(body, env["signature"], owner, PROFILE_NS)
    return {"id":owner, "name":body["name"], "description":body["description"], "revision":body["revision"]}


def local_profile(db, uid):
    row = db.execute("SELECT data FROM files JOIN objects USING(hash) WHERE owner=? AND path=?",
                     (uid,PROFILE_PATH)).fetchone()
    if row:
        try:
            return checked_profile(row[0], uid)
        except PEER_ERRORS:
            pass
    return None


def publish_profile(user, args):
    name, description = args["name"], args["description"]
    profile_fields(name,description)
    with database(True) as db:
        old = local_profile(db,user["id"])
        require(old or not db.execute("SELECT 1 FROM files WHERE owner=? AND path=?",
                (user["id"],PROFILE_PATH)).fetchone(), "profile path is occupied by another published file")
        revision = old["revision"] if old else 0
        require(type(args["revision"]) is int and args["revision"] == revision,
                "profile changed; refresh before editing")
        env = signed(user, PROFILE_NS, {"key":user["pub"], "name":name,
                     "description":description, "revision":revision+1})
        pudding_cups.store(db,user["id"],PROFILE_PATH,pack(env))
        return checked_profile(pack(env),user["id"])


def profile_records(db, uid):
    rows = db.execute("SELECT path,data FROM files JOIN objects USING(hash) WHERE owner=? "
                      "AND length(data)<=32768 AND (path=? OR path GLOB ?) ORDER BY path LIMIT 65",
                      (uid,PROFILE_PATH,"seeds/*/"+PROFILE_PATH)).fetchall()
    items = []
    for path, raw in rows[:64]:
        owner = uid if path == PROFILE_PATH else path.split("/")[1]
        try:
            checked_profile(raw,owner)
            items.append(json.loads(raw))
        except PEER_ERRORS:
            continue
    return {"items":items,"truncated":len(rows)>64}


def markdown_path(path):
    return path.lower().endswith((".md", ".markdown"))


def project_notes():
    found = []
    for root, dirs, names in os.walk(pudding_cups.ROOT):
        root = Path(root)
        dirs[:] = [d for d in dirs if not d.startswith(".") and not (root / d).is_symlink()]
        for name in names:
            path = root / name
            if not name.startswith(".") and markdown_path(name) and not path.is_symlink() and path.is_file():
                found.append(str(path.relative_to(pudding_cups.ROOT)))
    return sorted(found)


def read_markdown(path):
    src = pudding_cups.ROOT / pudding_cups.file_name(path)
    require(markdown_path(path) and src.resolve() == src and src.is_file(), "expected a project Markdown file")
    with src.open("rb") as stream:
        data = stream.read(pudding_cups.MAX_OBJECT + 1)
    require(len(data) <= pudding_cups.MAX_OBJECT, "note exceeds 16 MiB")
    return data.decode("utf-8")


def registered_notes(db, uid):
    index = pudding_cups.files(db, uid)
    notes = []
    for path, h in index.items():
        if not markdown_path(path) or path.startswith(("seeds/", "proofs/", "releases/", "note-index/")):
            continue
        if path.startswith("cap-seeds/"):
            _, gid, eid, filename = path.split("/")
            state = groups.read(db, uid, gid)
            if not state or eid not in groups.active_seeds(state) or filename != "note.md":
                continue
            event = state["events"][eid]["body"]
            module = state["events"][event["module"]]["body"]
            notes.append({"path": path, "hash": h, "capability": state["charter"]["body"]["name"],
                          "group": gid, "child": event["module"], "title": module["title"]})
            continue
        cap = ""
        descriptor = index.get("note-index/" + digest(path.encode()))
        if descriptor:
            raw = db.execute("SELECT data FROM objects WHERE hash=?", (descriptor,)).fetchone()[0]
            env = json.loads(raw)
            b = env["body"]
            verify_signature(b, env["signature"], uid, "pudding-cups.note.v1")
            if b["path"] == path and b["hash"] == h:
                cap = b["capability"]
        notes.append({"path": path, "hash": h, "capability": cap})
    return notes


def note_action(server, user, op, args):
    uid = user["id"]
    if op == "notes":
        answers, partial = query(server, user, "notes", {})
        items = [dict(n, owner=peer, name=page["name"]) for peer, page in answers.items() for n in page["items"]]
        return {"project": project_notes(), "published": items, "partial": partial}
    if op == "project-note":
        return read_markdown(args["path"])
    if op == "register-note":
        path = args["path"]
        require(not path.startswith(("seeds/", "releases/", "proofs/", "note-index/", "cap-seeds/")), "reserved path")
        data = read_markdown(path).encode()
        require(digest(data) == args["hash"], "file changed; reopen the note before registering")
        with database(True) as db:
            caps = CAPS + [obj["body"]["name"] for obj in proof_rows(db, uid, "handlers")]
            cap = args["capability"]
            require(cap == "" or cap in caps, "unknown personal capability")
            h = pudding_cups.store(db, uid, path, data)
            env = signed(user, "pudding-cups.note.v1", {"key": user["pub"], "path": path, "hash": h, "capability": cap})
            pudding_cups.store(db, uid, "note-index/" + digest(path.encode()), pack(env))
        return h
    peer, path, h = args["owner"], args["path"], args["hash"]
    require(DIGEST.fullmatch(peer) and DIGEST.fullmatch(h) and markdown_path(path), "invalid note")
    data = bytearray()
    while len(data) <= pudding_cups.MAX_OBJECT:
        replies, _ = query(server, user, "read-note", {"path": path, "hash": h, "offset": len(data)}, peer)
        require(peer in replies, "registered note unavailable")
        if not data and path.startswith("cap-seeds/"):
            check_publication(path, h, replies[peer]["certificate"])
        chunk = base64.b64decode(replies[peer]["chunk"], validate=True)
        require(len(chunk) <= 256 * 1024, "invalid chunk")
        data.extend(chunk)
        if len(chunk) < 256 * 1024:
            break
    require(len(data) <= pudding_cups.MAX_OBJECT and digest(data) == h, "note digest mismatch")
    return data.decode("utf-8")


def publication_certificate(state, eid):
    event = state["events"][eid]
    mid = event["body"]["module"]
    return {"charter": state["charter"], "module": state["events"][mid], "event": event,
            "votes": {k: state["votes"][k] for k in (eid, mid)}}


def check_publication(path, h, cert):
    _, gid, eid, filename = path.split("/")
    charter = cert["charter"]
    members = charter["body"]["members"]
    require(filename == "note.md" and groups.hashed(charter) == gid and
            groups.signer("charter", charter) in members, "invalid capability charter")
    event = cert["event"]["body"]
    require(groups.hashed(cert["event"]) == eid and event["kind"] == "markdown" and event.get("publish")
            and digest(event["text"].encode()) == h, "invalid published revision")
    for obj, expected in ((cert["module"], event["module"]), (cert["event"], eid)):
        body = obj["body"]
        require(groups.hashed(obj) == expected and body["group"] == gid and
                groups.signer("event", obj) in members, "wrong capability event")
        votes = cert["votes"][expected]
        ns = "approval" if body.get("review") == "explicit-v1" else "vote"
        require(set(votes) == set(members) and all(groups.signer(ns, vote) == voter and
                vote["body"]["event"] == expected and vote["body"]["group"] == gid for voter,vote in votes.items()),
                "publication needs all member signatures")
    require(cert["module"]["body"].get("format") == "markdown", "invalid note sub-capability")


def task_matches(task, text):
    return text.casefold() in " ".join((task["description"], task["goal"], task["owner"])).casefold()


def task_certificates(db, uid, text):
    for gid, raw in db.execute("SELECT gid,state FROM replicas WHERE owner=?", (uid,)):
        state = json.loads(raw)
        for task in groups.tasks(gid, state):
            publication = task["publication"]
            if publication and not task["closed"] and task_matches(task,text):
                ids = (task["id"], publication)
                yield {"charter": state["charter"], "events": [state["events"][i] for i in ids],
                       "votes": {i: state["votes"][i] for i in (gid, *ids)}}


def verified_task(cert):
    charter = cert["charter"]
    gid = groups.hashed(charter)
    members = charter["body"]["members"]
    require(1 <= len(members) <= 8 and members == sorted(set(members)) and
            groups.signer("charter",charter) in members, "invalid cup roster")
    state = {"charter":charter, "events":{}, "votes":{}}
    def verify_votes(eid, namespace):
        votes = cert["votes"][eid]
        require(set(votes) == set(members) and all(groups.signer(namespace,v) == uid and
                v["body"]["group"] == gid and v["body"]["event"] == eid for uid,v in votes.items()),
                "incomplete cup certificate")
        state["votes"][eid] = votes
    verify_votes(gid,"vote")
    require(len(cert["events"]) == 2, "invalid task certificate")
    for kind, event in zip(("task","publish-task"), cert["events"]):
        body = event["body"]
        eid = groups.hashed(event)
        require(body["group"] == gid and body["kind"] == kind and groups.signer("event",event) in members,
                "invalid published task")
        verify_votes(eid,"approval")
        groups.parents_valid(state,body,gid,certified_task=kind=="task")
        state["events"][eid] = event
    return next(groups.tasks(gid,state))


def route(server, envelope, trail, hops):
    body = envelope["body"]
    now = time.time()
    require(now < body["until"] <= now + 25 and type(hops) is int and 0 <= hops <= 4 and
            isinstance(trail, list) and len(trail) <= 4, "expired or invalid query")
    origin = identity_id(body["key"])
    verify_signature(body, envelope["signature"], origin, "pudding-cups.mesh.query.v1")
    query = digest(pack(envelope))
    uid = server.identity_id
    empty = {"answers": [], "partial": False}
    if uid in trail:
        return empty
    with server.seen_lock:
        server.seen = {k: t for k, t in server.seen.items() if t > now}
        if query in server.seen:
            return empty
        require(len(server.seen) < 2048, "mesh busy")
        server.seen[query] = body["until"]
    user = local_user(server)
    args = body["args"]
    dest = body["destination"]
    if not server.workspace_enabled:
        # Relay addresses and signature envelopes are transport data. Only full
        # nodes may dispatch a mesh payload to a local application handler.
        if dest==uid:
            return empty
        result=None
    elif body["kind"] == "search":
        term = args["text"]
        require(isinstance(term, str) and len(term) <= 180 and dest is None, "invalid search")
        with database() as db:
            matches = [o for o in proof_rows(db, uid, "open") if term.casefold() in
                       (o["body"]["goal"] + " " + user["name"]).casefold()]
            from itertools import islice
            published = list(islice(task_certificates(db, uid, term), 49))
        result = {"name": user["name"], "items": matches[:48], "tasks": published[:48],
                  "truncated": max(len(matches),len(published)) > 48}
    elif body["kind"]=="cup-directory":
        result=[]
        with database() as db:
            notes=registered_notes(db,uid)
            for gid,raw in db.execute("SELECT gid,state FROM replicas WHERE owner=?",(uid,)):
                state=json.loads(raw)
                published=[n for n in notes if n.get("group")==gid]
                tasks=[t["description"] for t in groups.tasks(gid,state) if t["publication"] and not t["closed"]]
                git=any(e["body"]["kind"]=="git-public" and groups.committed(state,i) for i,e in state["events"].items())
                objects=[{"title":b["title"],"hash":b["object"]} for b in groups.active_seeds(state).values()
                         if b["kind"]=="seed"]
                if published or tasks or git or objects:
                    result.append(dict(id=gid,name=state["charter"]["body"]["name"],notes=published,tasks=tasks,git=git,objects=objects))
    elif body["kind"] == "profiles":
        with database() as db:
            result = profile_records(db, uid)
    elif body["kind"] == "notes":
        with database() as db:
            result = {"name": user["name"], "items": registered_notes(db, uid)}
    elif body["kind"] in ("read-note", "seed-bytes"):
        require(isinstance(dest, str) and DIGEST.fullmatch(dest), "invalid note owner")
        result = None
        if uid == dest:
            path, offset = args["path"], args["offset"]
            require(type(offset) is int and 0 <= offset <= pudding_cups.MAX_OBJECT, "invalid offset")
            if body["kind"] == "read-note":
                require(markdown_path(path) and not path.startswith(("seeds/", "proofs/", "releases/", "note-index/")), "invalid note")
            with database() as db:
                row = db.execute("SELECT substr(data,?,?) FROM files JOIN objects USING(hash) "
                                 "WHERE owner=? AND (path=? OR ?='seed-bytes') AND hash=? LIMIT 1",
                                 (offset+1, 256*1024, uid, path, body["kind"], args["hash"])).fetchone()
                certificate = None
                if body["kind"] == "read-note" and path.startswith("cap-seeds/") and offset == 0:
                    _, gid, eid, _ = path.split("/")
                    state = groups.read(db, uid, gid)
                    require(eid in groups.active_seeds(state), "publication withdrawn")
                    certificate = publication_certificate(state, eid)
            require(row, "note changed or unavailable")
            result = {"chunk": base64.b64encode(row[0] or b"").decode(), "certificate": certificate}
    elif body["kind"]=="public-git":
        gid=args["gid"]
        require(DIGEST.fullmatch(gid),"invalid cup")
        with database() as db:
            result=cup_git.cached_offer(db,uid,gid)
    elif body["kind"] in ("replica-key","sealed-replica"):
        require(isinstance(dest,str) and DIGEST.fullmatch(dest),"invalid replica destination")
        result=None
        if uid==dest:
            result=({"box":server.box_keys[:32].hex()} if body["kind"]=="replica-key" else
                    replication.receive(server,user,origin,args["box"]))
    else:
        raise ValueError("unknown mesh request")
    answers = []
    if result is not None:
        answers.append(signed(user, "pudding-cups.mesh.answer.v1", {"key": user["pub"], "query": query, "data": result}))
        if dest:
            return {"answers": answers, "partial": False}
    peers = peer_list(server)
    if dest and server.workspace_enabled and getattr(server,"account_url",None):
        local=server.account_url(dest)
        if local: peers[dest]=local
    candidates = [k for k in sorted(peers) if k not in trail]
    if dest in candidates:
        candidates = [dest]
    if not hops or not candidates:
        return {"answers": answers, "partial": bool(candidates)}
    partial = len(candidates) > 3
    msg = {"request":envelope, "trail":trail+[uid], "hops":hops-1}
    def forward(peer):
        remaining = max(.2, body["until"] - time.time())
        return pudding_cups.cup_events.call(peers[peer],"relay.forward",msg,MAX_PACKET,remaining)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for future in concurrent.futures.as_completed([pool.submit(forward, p) for p in candidates[:3]]):
            try:
                sub = future.result()
                partial |= sub["partial"]
                for item in sub["answers"]:
                    if len(answers) >= 64 or len(pack(answers)) + len(pack(item)) > MAX_PACKET - 2048:
                        partial = True
                        break
                    answers.append(item)
            except PEER_ERRORS:
                partial = True
    return {"answers": answers, "partial": partial}


def query(server, user, kind, args, dest=None):
    body = {"key": user["pub"], "kind": kind, "args": args, "destination": dest,
            "until": int(time.time()) + 15, "nonce": secrets.token_hex(16)}
    env = signed(user, "pudding-cups.mesh.query.v1", body)
    result = route(server, env, [], 4)
    answers = {}
    for item in result["answers"]:
        try:
            b = item["body"]
            peer = identity_id(b["key"])
            require((not dest or peer == dest) and b["query"] == digest(pack(env)), "wrong reply")
            verify_signature(b, item["signature"], peer, "pudding-cups.mesh.answer.v1")
            answers[peer] = b["data"]
        except PEER_ERRORS:
            result["partial"] = True
    return answers, result["partial"]


def fetch_group_seeds(server, user, gid):
    uid = user["id"]
    with database(True) as db:
        state = groups.read(db, uid, gid)
        groups.reconcile_seeds(db, uid, gid, state)
        wanted = groups.active_seeds(state)
        index = pudding_cups.files(db, uid)
    for eid, event in wanted.items():
        path = "cap-seeds/" + gid + "/" + eid + "/object"
        if event["kind"] != "seed" or path in index:
            continue
        h = event["object"]
        for peer in dict.fromkeys([event["source"], *state["charter"]["body"]["members"]]):
            if peer == uid:
                continue
            try:
                data = bytearray()
                while len(data) <= pudding_cups.MAX_OBJECT:
                    replies, _ = query(server, user, "seed-bytes", {"path": "", "hash": h, "offset": len(data)}, peer)
                    require(peer in replies, "source unavailable")
                    chunk = base64.b64decode(replies[peer]["chunk"], validate=True)
                    require(len(chunk) <= 256 * 1024, "invalid object chunk")
                    data.extend(chunk)
                    if len(chunk) < 256 * 1024:
                        break
                require(len(data) <= pudding_cups.MAX_OBJECT and digest(data) == h, "incorrect seed bytes")
                with database(True) as db:
                    if eid in groups.active_seeds(groups.read(db, uid, gid)):
                        pudding_cups.store(db, uid, path, bytes(data))
                break
            except PEER_ERRORS:
                continue


def synchronize(server, user, gid):
    with database() as db:
        state = groups.read(db, user["id"], gid)
    require(state, "unknown group")
    incomplete = []
    for member in state["charter"]["body"]["members"]:
        if member == user["id"]:
            continue
        # A member whose copy changes during an exchange refuses the rest of it and asks for another try.
        for attempt in range(3):
            try:
                if replication.exchange(server,user,gid,member,query):
                    break
            except PEER_ERRORS:
                pass
        else:
            incomplete.append(member)
    fetch_group_seeds(server, user, gid)
    return incomplete


def sync_loop(server, stop):
    while not stop.wait(5):
        try:
            user = local_user(server)
            with database() as db:
                ids = list(db.execute("SELECT gid FROM replicas WHERE owner=?", (user["id"],)))
            for row in ids:
                if stop.is_set():
                    return
                synchronize(server, user, row[0])
        except PEER_ERRORS as e:
            print("pudding-cups: group sync:", e, file=pudding_cups.sys.stderr)


DRAFT_OPS = {"subcup","create","join","append","approve","publish-profile","compact"}


def drafts(db,uid,gid):
    state=groups.read(db,uid,gid)
    require(state,"unknown cup")
    home=state["charter"]["body"].get("service")=="personal"
    rows=db.execute("SELECT id,op,args FROM drafts WHERE owner=? AND "
                    "(json_extract(args,'$.gid')=? OR (? AND json_extract(args,'$.gid') IS NULL)) ORDER BY id",
                    (uid,gid,home))
    return [dict(id=r["id"],op=r["op"],args=json.loads(r["args"])) for r in rows]


def invitation(args):
    founder,gid=args["invite"].strip().split("/")
    require(DIGEST.fullmatch(gid) and DIGEST.fullmatch(founder),"invalid invitation")
    return founder,gid


def stage(db,user,op,args):
    require(op in DRAFT_OPS and isinstance(args,dict),"unknown staged action")
    if op=="join":
        invitation(args)
    elif op=="create":
        groups.label(args["name"])
        roster=args["members"]
        require(isinstance(roster,list) and all(DIGEST.fullmatch(m) for m in roster)
                and len(set(roster+[user["id"]]))<=8,"invalid member list")
    elif op=="publish-profile":
        profile_fields(args["name"],args["description"])
    else:
        state=groups.read(db,user["id"],args["gid"])
        require(state,"unknown cup")
        if op=="subcup":
            groups.validate_subcup(state,args["gid"],args["anchor"],args["name"],args["members"])
        if op=="append":
            groups.prepare_event(state,user,args["gid"],args["event"])
        if op=="approve":
            eid=args["event"]
            require(eid in state["events"] or (state.get("candidate") and
                    eid==groups.hashed(state["candidate"]["proposal"])),"unknown proposal")
    db.execute("INSERT OR IGNORE INTO drafts(owner,op,args) VALUES(?,?,?)",
               (user["id"],op,pack(args).decode()))


def draft_preview(server,user,row):
    op,args=row["op"],row["args"]
    before={}
    after={"action.json":json.dumps(args,indent=2,sort_keys=True)+"\n"}
    if op=="publish-profile":
        with database() as db:
            old=local_profile(db,user["id"])
        if old:
            before["profile.json"]=json.dumps({k:old[k] for k in ("name","description")},indent=2,sort_keys=True)+"\n"
        after={"profile.json":json.dumps({k:args[k] for k in ("name","description")},indent=2,sort_keys=True)+"\n"}
    if op=="approve":
        with database() as db:
            state=groups.read(db,user["id"],args["gid"])
        if args["event"] in state["events"]:
            return api(server,"git-diff",args)["diff"]
    if op=="append":
        event=args["event"]
        with database() as db:
            state=groups.read(db,user["id"],args["gid"])
        parent=state["events"].get(event["parents"][0],{}).get("body",{})
        for field,path in (("text","content.md"),("goal","goal.lean"),("term","proof.lean")):
            if field in event:
                after[path]=event[field]
                if field in parent:before[path]=parent[field]
    return cup_git.draft_diff(before,after)


def selected_drafts(db,uid,ids,scope):
    require(isinstance(ids,list) and ids and all(type(i) is int for i in ids),"select changes to commit")
    selection=set(ids)
    rows=[r for r in drafts(db,uid,scope) if r["id"] in selection]
    require(len(rows)==len(ids),"staging changed; review the current changes")
    return rows


def commit_drafts(server,user,ids,scope):
    uid=user["id"]
    with database() as db:
        rows=selected_drafts(db,uid,ids,scope)
    joins={}
    for row in rows:
        if row["op"]=="join":
            founder,gid=invitation(row["args"])
            parts=replication.exchange(server,user,gid,founder,query,fetch_join=True)
            require(parts,"founder unavailable")
            joins[row["id"]]=parts
    touched=set()
    with pudding_cups.transaction() as db:
        require(selected_drafts(db,uid,ids,scope)==rows,"staging changed; review the current changes")
        files=[r["args"] for r in rows if r["op"]=="file"]
        if files:
            event=cup_git.prepare_files(groups.read(db,uid,scope),scope,files)
            groups.append(user,scope,event)
            touched.add(scope)
        for row in rows:
            op,args=row["op"],row["args"]
            gid=args.get("gid")
            if op=="file":continue
            if op=="join":
                _,gid=invitation(args)
                for part in joins[row["id"]]:groups.merge(db,user,gid,part,joining=True)
            elif op=="subcup":
                state=groups.read(db,uid,gid)
                anchor=args["anchor"]
                groups.validate_subcup(state,gid,anchor,args["name"],args["members"])
                child=groups.create(user,args["name"],args["members"],origin={"cup":gid,"anchor":anchor})
                charter=groups.read(db,uid,child)["charter"]
                groups.append(user,gid,dict(kind="subcup",parents=[anchor],title=args["name"],charter=charter))
                touched.add(child)
            else:
                result=api(server,op,args)
                if op=="create":gid=result
            if gid:touched.add(gid)
        db.executemany("DELETE FROM drafts WHERE owner=? AND id=?",[(uid,i) for i in ids])
    pending=set()
    for gid in touched:
        try:
            pending.update(synchronize(server,user,gid))
        except PEER_ERRORS:
            pending.add(gid)
    return {"pending":sorted(pending)}


def api(server, op, args):
    user = local_user(server)
    uid = user["id"]
    if op=="cup-directory":
        answers,partial=query(server,user,op,{})
        entries={}
        for peer,page in answers.items():
            for item in page:
                gid=item["id"]
                require(DIGEST.fullmatch(gid),"invalid published cup")
                entry=entries.setdefault(gid,dict(id=gid,name=item["name"],notes={},tasks=set(),git=False,objects={}))
                entry["git"] |= item["git"]
                entry["tasks"].update(item["tasks"])
                for obj in item.get("objects",[]):
                    entry["objects"][obj["hash"]]=obj
                for note in item["notes"]:
                    if note["group"]==gid and note["path"].startswith("cap-seeds/"+gid+"/"):
                        entry["notes"][note["path"]]=dict(note,owner=peer)
        return {"items":[dict(e,notes=list(e["notes"].values()),tasks=sorted(e["tasks"]),objects=list(e["objects"].values())) for e in entries.values()],
                "partial":partial}
    if op=="stage-file":
        gid=args["gid"]
        path=pudding_cups.file_name(args["path"])
        src=pudding_cups.ROOT/path
        require(src.resolve()==src and src.is_file(),"expected a regular project file")
        with src.open("rb") as stream:data=stream.read(cup_git.MAX_PACK+1)
        require(len(data)<=cup_git.MAX_PACK,"file exceeds the 1 MiB proposal limit")
        item=dict(gid=gid,path=path,data=base64.b64encode(data).decode())
        with database(True) as db:
            state=groups.read(db,uid,gid)
            require(state and groups.committed(state,gid),"join an approved cup first")
            cup_git.prepare_files(state,gid,[item],stage=True)
            db.execute("DELETE FROM drafts WHERE owner=? AND op='file' AND json_extract(args,'$.gid')=? AND json_extract(args,'$.path')=?",(uid,gid,path))
            db.execute("INSERT INTO drafts(owner,op,args) VALUES(?,?,?)",(uid,"file",pack(item).decode()))
        return True
    if op=="stage":
        with database(True) as db:stage(db,user,args["op_name"],args["args"])
        return True
    if op=="unstage":
        with database(True) as db:db.execute("DELETE FROM drafts WHERE owner=? AND id=?",(uid,args["id"]))
        return True
    if op=="staged":
        scope=args.get("gid")
        with database(not scope) as db:
            scope=scope or groups.service_group(db,user,"personal")
            rows=drafts(db,uid,scope)
        result=[]
        for row in rows:
            if row["op"]=="file":
                with database() as db:state=groups.read(db,uid,scope)
                try:diff=cup_git.prepare_files(state,scope,[row["args"]],preview_only=True)
                except ValueError as err:diff=str(err)
                result.append(dict(row,args={"path":row["args"]["path"],"gid":scope},diff=diff))
            else:result.append(dict(row,diff=draft_preview(server,user,row)))
        return result
    if op=="commit":
        with database(True) as db:
            personal=groups.service_group(db,user,"personal") if not args.get("gid") else None
        return commit_drafts(server,user,args["ids"],args.get("gid") or personal)
    if op == "client-context":
        nonce = args["nonce"]
        require(isinstance(nonce,str) and len(nonce)==48, "invalid client challenge")
        return signed(user, "pudding-cups.client.v1", {"key":user["pub"],"project":str(pudding_cups.ROOT),"nonce":nonce,
                                                  "serve_proofs":server.serve_proofs,"sync_cups":server.sync_cups,
                                                  "forward":server.forward_proofs})
    if op == "publish-profile":
        return publish_profile(user,args)
    if op == "profiles":
        answers, partial = query(server,user,"profiles",{})
        profiles = {}
        for page in answers.values():
            try:
                partial |= page["truncated"]
                for env in page["items"]:
                    uid_key = identity_id(env["body"]["key"])
                    item = checked_profile(pack(env),uid_key)
                    rank = (item["revision"],digest(pack(env)))
                    if uid_key not in profiles or rank > profiles[uid_key][0]:
                        profiles[uid_key] = (rank,item)
            except PEER_ERRORS:
                partial = True
        return {"items":sorted((p for _,p in profiles.values()),key=lambda p:(p["name"].casefold(),p["id"])),
                "partial":partial}
    if op == "project-note-list":
        return project_notes()
    if op in ("notes", "register-note", "project-note", "published-note"):
        return note_action(server, user, op, args)
    if op == "approve":
        groups.approve(user, args["gid"], args["event"])
        return True
    if op in ("save-peer","remove-peer"):
        peer=args["id"]
        require(isinstance(peer,str) and DIGEST.fullmatch(peer),"invalid peer fingerprint")
        with database(True) as db:
            if op=="save-peer":
                require(peer!=uid,"enter another peer's fingerprint")
                db.execute("INSERT OR REPLACE INTO seeds VALUES(?,?,?)",(uid,*pudding_cups.seed_values(peer,args["url"])))
            else:
                db.execute("DELETE FROM seeds WHERE owner=? AND id=?",(uid,peer))
        return True
    if op == "workspace":
        with database(True) as db:
            handlers = [o["body"] for o in proof_rows(db, uid, "handlers")]
            states = [json.loads(r[0]) for r in db.execute("SELECT state FROM replicas WHERE owner=?", (uid,))]
            services = {s["charter"]["body"].get("service") for s in states}
            request_services = {"proof-requests"} if proof_rows(db, uid, "open") else set()
            for service in (request_services | {"personal"} | set(server.capabilities) | {h["name"] for h in handlers}) - services:
                groups.service_group(db, user, service)
            replicas = [groups.summary(gid, json.loads(raw)) for gid, raw in
                        db.execute("SELECT gid,state FROM replicas WHERE owner=?", (uid,))]
            for g in replicas:
                g["remote"]="cup://"+g["id"]
                g["cache_enabled"]=bool(db.execute("SELECT 1 FROM history_settings WHERE owner=? AND gid=?",(uid,g["id"])).fetchone())
            accounts=[{"id":r["id"],"name":(local_profile(db,r["id"]) or r)["name"]}
                      for r in db.execute("SELECT id,name FROM users ORDER BY name")]
            counts={scope or "home":n for scope,n in db.execute(
                "SELECT json_extract(args,'$.gid'),count(*) FROM drafts WHERE owner=? GROUP BY 1",(uid,))}
            return {"personal":next(g["id"] for g in replicas if g["service"]=="personal"),
                    "stageCounts":counts,"staged":sum(counts.values()),"accounts":accounts,"profile": local_profile(db,uid), "identity": {"id": uid, "name": user["name"]}, "peers": peer_list(server),
                    "configuredPeers":seeds(db,uid),"defaultPeer":{"id":pudding_cups.BOOTSTRAP_ID,"url":pudding_cups.BOOTSTRAP_URL},
                    "capabilities": server.capabilities, "handlers": [o["body"] for o in proof_rows(db, uid, "handlers")],
                    "requests": [dict(o["body"], id=digest(pack(o)), owner=user["name"]) for o in proof_rows(db, uid, "open")],
                    "groups": replicas, "objects": pudding_cups.files(db, uid)}
    if op == "search":
        answers, partial = query(server, user, "search", {"text": args["text"]})
        rows = {}
        for peer, page in answers.items():
            try:
                partial |= page["truncated"]
                for cert in page.get("tasks", []):
                    task = verified_task(cert)
                    if task_matches(task,args["text"]):
                        rows[task["id"]] = task
                for obj in page["items"]:
                    b = obj["body"]
                    verify_signature(b, obj["signature"], peer, "pudding-cups.proof.v1.bounty")
                    bid = digest(pack(obj))
                    rows[bid] = dict(b, id=bid, owner=page["name"])
            except PEER_ERRORS:
                partial = True
        with database() as db:
            for gid, raw in db.execute("SELECT gid,state FROM replicas WHERE owner=?", (uid,)):
                for task in groups.tasks(gid,json.loads(raw)):
                    if task["closed"]:
                        rows.pop(task["id"],None)
                    elif task["committed"] and task_matches(task,args["text"]):
                        rows[task["id"]] = task
        return {"items": list(rows.values()), "nodes": len(answers), "partial": partial}
    if op == "create":
        return groups.create(user, args["name"], args["members"])
    if op == "join":
        founder, gid = args["invite"].strip().split("/")
        require(DIGEST.fullmatch(gid) and DIGEST.fullmatch(founder), "invalid invitation")
        require(replication.exchange(server,user,gid,founder,query,joining=True),"founder unavailable")
        synchronize(server, user, gid)
        return gid
    if op=="public-git":
        gid=args["gid"]
        answers,_=query(server,user,"public-git",{"gid":gid})
        offers=[]
        for offer in answers.values():
            try:
                offers.append(cup_git.verify_offer(gid,offer))
            except PEER_ERRORS:
                continue
        require(offers,"no publicly approved Git commit found")
        return max(offers,key=lambda e:e[0])[1]
    if op=="git-diff":
        gid=args["gid"]
        with database() as db:
            state=groups.read(db,uid,gid)
        require(state and args["event"] in state["events"],"unknown Git proposal")
        eid=args["event"]
        b=state["events"][eid]["body"]
        if b["kind"]=="git-change":
            return {"commit":b["commit"],"diff":cup_git.inspect_pack(b["base"],b["commit"],b["pack"],b["parents"]==[gid])}
        import tempfile
        with tempfile.TemporaryDirectory() as repo:
            cup_git.make_bare(repo)
            tip=cup_git.projection(repo,gid,state)[eid]
            patch=cup_git.preview(cup_git.cmd(repo,"diff","--no-ext-diff",tip+"^",tip))
            return {"commit":tip,"diff":patch}
    if op in ("compact","history-settings","history-cache"):
        gid=args["gid"]
        with database(op!="history-cache") as db:
            state=groups.read(db,uid,gid)
            require(state,"unknown cup")
            if op=="compact":
                require(groups.signer("charter",state["charter"])==uid,"the founder coordinates checkpoints")
                groups.merge(db,user,gid,{"charter":state["charter"],"events":{},"votes":{}},keep=0)
                return True
            if op=="history-settings":
                enabled=args["enabled"]
                require(type(enabled) is bool,"invalid retention setting")
                if enabled: db.execute("INSERT OR IGNORE INTO history_settings VALUES(?,?)",(uid,gid))
                else: db.execute("DELETE FROM history_settings WHERE owner=? AND gid=?",(uid,gid))
                return True
            cached={i:json.loads(raw) for i,raw in db.execute(
                "SELECT id,data FROM history_cache WHERE owner=? AND gid=?",(uid,gid))}
            raw=pack({"state":state,"cached":cached})
            return {"checksum":digest(raw),"data":base64.b64encode(raw).decode()}
    if op == "append":
        return groups.append(user, args["gid"], args["event"])
    if op == "refresh":
        return synchronize(server, user, args["gid"])
    raise ValueError("unknown workspace action")


def local_access(handler):
    host = handler.headers.get("Host", "")
    port = handler.server.server_port
    return ipaddress.ip_address(handler.client_address[0]).is_loopback and host in (
        f"localhost:{port}", f"127.0.0.1:{port}", f"[::1]:{port}")


def send(handler, code, data, mime):
    handler.send_response(code)
    handler.send_header("Content-Type", mime)
    handler.send_header("X-Content-Type-Options", "nosniff")
    handler.send_header("Cache-Control", "no-store")
    handler.send_header("Content-Security-Policy", "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'none'; frame-ancestors 'none'; object-src 'none'; base-uri 'none'; form-action 'none'")
    handler.send_header("Content-Length", str(len(data)))
    handler.end_headers()
    handler.wfile.write(data)


def handle(handler, post):
    server = handler.server
    events = handler.path in ("/node/events","/node/peer-events") and post
    relay = (events or handler.path == "/node/relay") and post
    slots = server.relay_slots if relay else server.ui_slots
    if not slots.acquire(blocking=False):
        return send(handler, 503, pack({"error": "node busy"}), "application/json")
    try:
        if not relay:
            require(local_access(handler), "open the workspace on localhost")
        if not post:
            assets = {"/": ("index.html", "text/html; charset=utf-8"), "/app.js": ("app.js", "text/javascript"),
                      "/style.css": ("style.css", "text/css"), "/katex.js": ("vendor/katex.min.js", "text/javascript"),
                      "/markdown.js": ("vendor/markdown-it.min.js", "text/javascript"),
                      "/event-channel.js": ("event-channel.js", "text/javascript")}
            filename, mime = assets[handler.path]
            return send(handler, 200, (ASSETS / filename).read_bytes(), mime)
        require(handler.headers.get_content_type() == "application/json", "JSON request required")
        if not relay:
            require(handler.headers.get("Origin") == "http://" + handler.headers["Host"], "origin mismatch")
        size = int(handler.headers.get("Content-Length", 0))
        require(0 < size <= MAX_PACKET, "invalid request size")
        handler.connection.settimeout(16)
        msg = json.loads(handler.rfile.read(size))
        import cup_events
        if not events:
            kind = "relay.forward" if relay else "ui."+handler.path[len("/node/ui/"):]
            msg = cup_events.event(kind,msg)
        workspace = (handler.path != "/node/peer-events" and server.workspace_enabled and
                     local_access(handler) and handler.headers.get("Origin") == "http://" + handler.headers["Host"])
        result = cup_events.dispatch(server,msg,workspace=workspace)
        send(handler, 200, pack(result), "application/json")
    except PEER_ERRORS as e:
        send(handler, 400, pack({"error": str(e)}), "application/json")
    finally:
        slots.release()
