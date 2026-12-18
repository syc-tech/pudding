"""Pudding Cups v1 event protocol. Transport adapters supply workspace authority out of band."""
import base64
import json
import secrets
import socketserver
import struct
import threading
import time
from urllib.error import HTTPError
from urllib.request import Request

import pudding_cups as b

VERSION = 1
MAX_FRAME = 6 * 1024 * 1024
MAX_MAIL = 128 * 1024
WEEK = 7 * 86400
MAIL_NS = "pudding-cups.mailbox.v1"
DDL = (
    "mail_keys(owner TEXT PRIMARY KEY,keys BLOB)",
    "mail_addresses(relay TEXT,recipient TEXT,expires INTEGER,address BLOB,PRIMARY KEY(relay,recipient))",
    "mail_pending(relay TEXT,id TEXT,sender TEXT,recipient TEXT,expires INTEGER,offer BLOB,payload BLOB,PRIMARY KEY(relay,id))",
    "mail_log(relay TEXT,id TEXT,sender TEXT,recipient TEXT,expires INTEGER,offer BLOB,receipt BLOB,PRIMARY KEY(relay,id))",
    "mail_inbox(owner TEXT,id TEXT,offer BLOB,payload BLOB,PRIMARY KEY(owner,id))",
)


def event(kind, data):
    return {"v": VERSION, "type": kind, "data": data}


def call(origin, kind, data, limit=1024*1024, timeout=10):
    def post(path, body):
        return Request(origin+path,data=b.pack(body),headers={"Content-Type":"application/json"})
    try:
        return json.loads(b.fetch(post("/node/events",event(kind,data)),limit,timeout))
    except HTTPError as error:
        if error.code != 404:
            raise
        # Read and forward through peers which predate the event endpoint.
        legacy_posts = {"mesh.announce":"/mesh/announce","relay.forward":"/node/relay",
                        "proof.submit":"/proof/submit","proof.invoke":"/proof/invoke"}
        if kind in legacy_posts:
            raw = b.fetch(post(legacy_posts[kind],data),limit,timeout)
            return json.loads(raw) if raw else {}
        if kind == "object.get":
            raw = b.fetch(origin+"/objects/"+subject(data["hash"]),limit,timeout)
            return {"bytes":base64.b64encode(raw).decode()}
        if kind == "mesh.find":
            path = "/mesh/find/"+subject(data["target"])
        elif kind == "mesh.self":
            path = "/mesh/self"
        elif kind == "inventory.get":
            path = "/inventory"
        else:
            raise
        return json.loads(b.fetch(origin+path,limit,timeout))


def object_bytes(origin, digest, limit):
    raw = call(origin, "object.get", {"hash": digest}, 4*((limit+2)//3)+100)
    data = base64.b64decode(raw["bytes"], validate=True)
    b.require(len(data) <= limit and b.digest(data) == digest, "incorrect object")
    return data


def subject(value):
    b.require(isinstance(value, str) and b.DIGEST.fullmatch(value), "invalid digest")
    return value


def signed_mail(user, relay, action, **fields):
    body = dict(fields, key=user["pub"], relay=relay, action=action)
    return b.signed(user, MAIL_NS, body)


def check_mail(env, relay, action):
    body = env["body"]
    fields = {"accepted":{"id","expires"}, "register": {"box","expires"}, "offer": {"recipient","hash","nonce","expires"}, "list": {"until","after"},
              "get": {"id","until"}, "status": {"id","until"}, "receipt": {"id","hash"}}
    b.require(set(body) == fields[action] | {"key","action","relay"} and
              body["relay"] == relay and body["action"] == action and len(b.pack(env)) <= 4096,
              "invalid mailbox statement")
    uid = b.identity_id(body["key"])
    b.verify_signature(body, env["signature"], uid, MAIL_NS)
    return body, uid


def prune(db,now):
    for table in ("mail_pending","mail_log","mail_addresses"):
        db.execute("DELETE FROM "+table+" WHERE expires<=?",(now,))


def expiry_loop(stop):
    while not stop.is_set():
        with b.database(True) as db:
            prune(db,int(time.time()))
        stop.wait(60)


def pending_status(db,relay,mid,expires):
    user = db.execute("SELECT * FROM users WHERE id=?",(relay,)).fetchone()
    acceptance = signed_mail(user,relay,"accepted",id=mid,expires=expires)
    return {"id":mid,"state":"pending","acceptance":acceptance}


def verify_pending(result,relay,mid):
    body, signer = check_mail(result["acceptance"],relay,"accepted")
    b.require(signer == relay and body["id"] == mid and body["expires"] > time.time(),
              "invalid relay acceptance")


def mailbox(relay, action, data):
    now = int(time.time())
    if action == "address":
        with b.database() as db:
            row = db.execute("SELECT address FROM mail_addresses WHERE relay=? AND recipient=? AND expires>?",
                             (relay,subject(data["recipient"]),now)).fetchone()
        b.require(row,"recipient must register their mailbox on this relay")
        return json.loads(row[0])
    b.require(action in ("register","offer","list","get","status","receipt"), "unknown mailbox event")
    env = data["signed"]
    body, actor = check_mail(env, relay, action)
    if action in ("list","get","status"):
        b.require(type(body["until"]) is int and now <= body["until"] <= now+120, "expired query")
    if action == "offer":
        recipient = subject(body["recipient"])
        subject(body["nonce"])
        expires = body["expires"]
        b.require(type(expires) is int and now < expires <= now+WEEK, "invalid offer lifetime")
        payload = base64.b64decode(data["bytes"], validate=True)
        b.require(len(payload) <= MAX_MAIL and b.digest(payload) == body["hash"], "invalid payload")
        mid = b.digest(b.pack(body))
    elif action not in ("register","list"):
        mid = subject(body["id"])
    with b.database(True) as db:
        prune(db,now)
        if action == "register":
            subject(body["box"])
            expires = body["expires"]
            b.require(type(expires) is int and now < expires <= now + 30*86400, "invalid registration lifetime")
            existing = db.execute("SELECT expires FROM mail_addresses WHERE relay=? AND recipient=?",(relay,actor)).fetchone()
            b.require(existing or db.execute("SELECT count(*) FROM mail_addresses").fetchone()[0] < 8192,
                      "address directory full")
            if not existing or existing[0] <= expires:
                db.execute("INSERT OR REPLACE INTO mail_addresses VALUES(?,?,?,?)",(relay,actor,expires,b.pack(env)))
            return {"recipient":actor}
        if action == "list":
            after = body["after"]
            b.require(after == "" or subject(after), "invalid mailbox cursor")
            ids = db.execute("SELECT id FROM mail_pending WHERE relay=? AND recipient=? AND id>? ORDER BY id LIMIT 64",
                             (relay,actor,after))
            return {"ids": [r[0] for r in ids]}
        args = (relay, mid)
        pending = db.execute("SELECT * FROM mail_pending WHERE relay=? AND id=?", args).fetchone()
        log = db.execute("SELECT * FROM mail_log WHERE relay=? AND id=?", args).fetchone()
        row = pending or log
        if action == "offer" and row is None:
            b.require(db.execute("SELECT 1 FROM mail_addresses WHERE relay=? AND recipient=?",
                                 (relay,recipient)).fetchone(),"unregistered recipient")
            count, used = db.execute("SELECT count(*),coalesce(sum(length(payload)),0) FROM mail_pending").fetchone()
            logs = db.execute("SELECT count(*) FROM mail_log").fetchone()[0]
            b.require(count < 1024 and used + len(payload) <= 32*1024*1024 and logs+count < 8192,
                      "relay mailbox full")
            db.execute("INSERT INTO mail_pending VALUES(?,?,?,?,?,?,?)",
                       (*args,actor,recipient,expires,b.pack(env),payload))
            return pending_status(db,relay,mid,expires)
        b.require(row and actor in (row["sender"],row["recipient"]), "unknown delivery")
        if action == "get":
            b.require(pending and actor == row["recipient"], "delivery unavailable")
            return {"signed":json.loads(row["offer"]), "bytes":base64.b64encode(row["payload"]).decode()}
        if action == "receipt":
            offer = json.loads(row["offer"])["body"]
            b.require(actor == row["recipient"] and body["hash"] == offer["hash"], "incorrect receipt")
            if pending:
                db.execute("INSERT INTO mail_log VALUES(?,?,?,?,?,?,?)",
                           (*args,row["sender"],actor,max(now+WEEK,row["expires"]),row["offer"],b.pack(env)))
                db.execute("DELETE FROM mail_pending WHERE relay=? AND id=?", args)
                return {"id":mid,"state":"received","offer":json.loads(row["offer"]),"receipt":env}
        if log:
            return {"id":mid,"state":"received","offer":json.loads(log["offer"]),"receipt":json.loads(log["receipt"])}
        return pending_status(db,relay,mid,row["expires"])


def dispatch(server, message, *, workspace=False):
    import node_ui
    b.require(type(message) is dict and type(message.get("v")) is int and message["v"] == VERSION,
              "unsupported event version")
    kind, data = message["type"], message["data"]
    b.require(isinstance(kind,str) and isinstance(data,dict), "invalid event")
    uid = server.identity_id
    if kind.startswith("ui."):
        b.require(workspace and server.workspace_enabled, "local workspace required")
        args = data.copy()
        account = args.pop("_account", None)
        return node_ui.api(server.account_node(account) if account else server, kind[3:], args)
    if kind.startswith("mail."):
        return mailbox(uid, kind[5:], data)
    if kind == "relay.forward":
        return node_ui.route(server, data["request"], data["trail"], data["hops"])
    if kind == "mesh.announce":
        b.require(len(b.pack(data)) <= b.MAX_MANIFEST, "announcement too large")
        server.mesh.receive(data)
        return {}
    with b.database() as db:
        user = db.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()
        if kind == "inventory.get":
            return json.loads(b.manifest(db, user, server.capabilities))
        if kind == "mesh.find":
            return b.mesh_lookup(db,user,subject(data["target"]),server.mesh)
        if kind == "mesh.self":
            with server.mesh.lock:
                lease = server.mesh.leases.get(uid)
            b.require(lease, "no current lease")
            return b.signed(user,b.MESH_NS,lease)
        if kind == "object.get":
            row = db.execute("SELECT data FROM objects JOIN files USING(hash) WHERE owner=? AND hash=? LIMIT 1",
                             (uid,subject(data["hash"]))).fetchone()
            b.require(row, "object unavailable")
            return {"bytes":base64.b64encode(row[0]).decode()}
    if kind in ("proof.submit","proof.invoke"):
        import bounties
        b.require(server.serve_proofs and len(b.pack(data)) <= bounties.LIMIT, "proof service unavailable")
        b.require(server.proof_slots.acquire(blocking=False), "proof service busy")
        try:
            if kind == "proof.submit":
                b.require(data["body"]["mode"] == "public", "expected public referral")
                return {"response":bounties.save_response(user,data)}
            return bounties.invoke_local(user,data["handler"],data["bounty"])
        finally:
            server.proof_slots.release()
    raise ValueError("unknown event type")


def start_tcp(server, port, stop):
    class Frames(socketserver.StreamRequestHandler):
        def handle(self):
            self.connection.settimeout(16)
            while True:
                try:
                    prefix = self.rfile.read(4)
                    if len(prefix) != 4:
                        return
                    size, = struct.unpack("!I", prefix)
                    if not 0 < size <= MAX_FRAME:
                        return
                    raw = self.rfile.read(size)
                    if len(raw) != size:
                        return
                    try:
                        reply = {"ok": dispatch(server,json.loads(raw))}
                    except b.PEER_ERRORS:
                        reply = {"error":"invalid or unavailable event"}
                    raw = b.pack(reply)
                    self.wfile.write(struct.pack("!I",len(raw))+raw)
                except OSError:
                    return

    class Listener(socketserver.ThreadingTCPServer):
        daemon_threads = True
        allow_reuse_address = True

        def process_request(self, request, address):
            if server.relay_slots.acquire(blocking=False):
                super().process_request(request,address)
            else:
                self.shutdown_request(request)

        def process_request_thread(self, request, address):
            try:
                super().process_request_thread(request,address)
            finally:
                server.relay_slots.release()

    listener = Listener((server.server_address[0],port), Frames)
    threading.Thread(target=listener.serve_forever,daemon=True).start()
    def close():
        stop.wait()
        listener.shutdown()
        listener.server_close()
    threading.Thread(target=close,daemon=True).start()


def arguments(subs):
    sub = subs.add_parser("mail", help="send, receive and inspect durable relay deliveries")
    actions = sub.add_subparsers(dest="mail_action",required=True)
    for action, fields in {"register":("relay",),"send":("relay","recipient","file"), "receive":("relay",),
                           "status":("relay","id"), "inbox":(), "save":("id","file")}.items():
        parser = actions.add_parser(action)
        for field in fields:
            parser.add_argument(field)


def checked_delivery(user_id, mid, offer, payload):
    body, _ = check_mail(offer, subject(offer["body"]["relay"]), "offer")
    b.require(body["recipient"] == user_id and b.digest(b.pack(body)) == mid and
              len(payload) <= MAX_MAIL and b.digest(payload) == body["hash"], "incorrect delivery")
    return body


def command(args, user):
    import replication
    from pathlib import Path
    action, uid = args.mail_action, user["id"]
    if action in ("inbox","save"):
        with b.database() as db:
            if action == "inbox":
                return [r[0] for r in db.execute("SELECT id FROM mail_inbox WHERE owner=? ORDER BY rowid",(uid,))]
            row = db.execute("SELECT payload FROM mail_inbox WHERE owner=? AND id=?",(uid,subject(args.id))).fetchone()
        b.require(row, "unknown local delivery")
        payload = replication.box(2,local_keys(uid),row[0])
        with open(args.file,"xb") as out:
            out.write(payload)
        return {"id":args.id}
    relay = subject(args.relay)
    with b.database() as db:
        url = b.seeds(db,uid).get(relay)
    b.require(url, "add the mailbox relay as a seed first")
    parts = b.urlsplit(url)
    b.require(parts.scheme == "https" or parts.hostname in ("127.0.0.1","localhost","::1"),
              "use HTTPS for a remote mailbox")
    def request(kind, **fields):
        signed = signed_mail(user,relay,kind,**fields)
        return call(url,"mail."+kind,{"signed":signed})
    def read(kind, **fields):
        return request(kind,until=int(time.time())+60,**fields)
    if action == "register":
        return request("register",box=local_keys(uid)[:32].hex(),expires=int(time.time())+30*86400-60)
    if action == "send":
        with Path(args.file).open("rb") as source:
            payload = source.read(MAX_MAIL+1)
        b.require(len(payload)<=MAX_MAIL, "mail exceeds 128 KiB")
        recipient = subject(args.recipient)
        address = call(url,"mail.address",{"recipient":recipient})
        registration, signer = check_mail(address,relay,"register")
        b.require(signer == recipient and registration["expires"] > time.time(), "invalid recipient registration")
        payload = replication.box(1,bytes.fromhex(subject(registration["box"])),payload)
        b.require(len(payload)<=MAX_MAIL, "encrypted mail exceeds 128 KiB")
        offer = signed_mail(user,relay,"offer",recipient=subject(args.recipient),nonce=secrets.token_hex(32),
                            expires=int(time.time())+WEEK-60,hash=b.digest(payload))
        result = call(url,"mail.offer",{"signed":offer,"bytes":base64.b64encode(payload).decode()})
        b.require(result["id"] == b.digest(b.pack(offer["body"])), "incorrect delivery ID")
        verify_pending(result,relay,result["id"])
        return result
    if action == "status":
        mid = subject(args.id)
        result = read("status",id=mid)
        b.require(result["id"] == mid and result["state"] in ("pending","received"),"incorrect status")
        if result["state"] == "received":
            offer, sender = check_mail(result["offer"],relay,"offer")
            receipt, signer = check_mail(result["receipt"],relay,"receipt")
            b.require(b.digest(b.pack(offer)) == mid and uid in (sender,offer["recipient"]) and
                      signer == offer["recipient"] and receipt["id"] == mid and receipt["hash"] == offer["hash"],
                      "incorrect delivery evidence")
        else:
            verify_pending(result,relay,mid)
        return result
    def receive_one(mid):
        item = read("get",id=subject(mid))
        offer = item["signed"]
        payload = base64.b64decode(item["bytes"], validate=True)
        body = checked_delivery(uid,mid,offer,payload)
        b.require(body["relay"] == relay,"incorrect relay")
        replication.box(2,local_keys(uid),payload)
        with b.database(True) as db:
            db.execute("INSERT OR IGNORE INTO mail_inbox VALUES(?,?,?,?)",(uid,mid,b.pack(offer),payload))
        request("receipt",id=mid,hash=body["hash"])
    received, failures, cursor = [], [], ""
    for _ in range(16):
        ids = read("list",after=cursor)["ids"]
        b.require(isinstance(ids,list) and len(ids)<=64 and
                  all(subject(mid) and mid > cursor for mid in ids) and ids == sorted(set(ids)),
                  "invalid delivery list")
        for mid in ids:
            try:
                receive_one(mid)
                received.append(mid)
            except b.PEER_ERRORS:
                failures.append(mid)
        if len(ids) < 64:
            break
        cursor = ids[-1]
    b.require(not failures,"undelivered items (retained for retry): " + ", ".join(failures))
    return received

def local_keys(uid):
    import replication
    with b.database(True) as db:
        row = db.execute("SELECT keys FROM mail_keys WHERE owner=?",(uid,)).fetchone()
        if row:
            return row[0]
        keys = replication.box(0)
        b.require(len(keys)==64,"mailbox key generation failed")
        db.execute("INSERT INTO mail_keys VALUES(?,?)",(uid,keys))
        return keys
