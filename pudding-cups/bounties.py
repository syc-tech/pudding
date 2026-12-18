"""Signed proof market. Peer expressions are parsed as data before Lean sees them."""
import functools
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile

import cup_events
from pudding_cups import (ROOT, DIGEST, MAX_MANIFEST, PEER_ERRORS, database, digest, fetch, files,
                   identity_id, pack, require, seeds, signed, store, token, verify_manifest,
                   verify_signature)

PREFIX = "proofs/"
LEX = re.compile(r"\s+|=>|->|→|∀|λ|[(),:=]|[0-9]+|[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
RESERVED = {"fun", "forall", "Prop", "Type"}
LIMIT = 65536


class Expr:
    """A small, closed grammar. Only the renderer emits Lean syntax."""
    def __init__(self, source):
        require(isinstance(source, str) and 0 < len(source) <= 2048, "invalid expression size")
        tokens = LEX.findall(source)
        require("".join(tokens) == source, "unsupported expression character")
        self.ts = [t for t in tokens if not t.isspace()]
        require(0 < len(self.ts) <= 160, "expression too complex")
        self.i = 0

    def peek(self):
        return self.ts[self.i] if self.i < len(self.ts) else ""

    def take(self, wanted=None):
        t = self.peek()
        require(t and (wanted is None or t == wanted), "expected " + (wanted or "expression"))
        self.i += 1
        return t

    def expr(self):
        if self.peek() in ("fun", "λ", "forall", "∀"):
            lam = self.take() in ("fun", "λ")
            typed = self.peek() == "("
            if typed:
                self.take("(")
            name = self.take()
            require(IDENT.fullmatch(name) and name not in RESERVED, "expected binder name")
            binder = "«" + name + "»"
            if typed:
                self.take(":")
                binder = "(" + binder + " : " + self.expr() + ")"
                self.take(")")
            require(lam or typed, "forall requires a typed binder")
            self.take("=>" if lam else ",")
            return ("(fun " if lam else "(∀ ") + binder + (" => " if lam else ", ") + self.expr() + ")"
        left = self.app()
        if self.peek() == "=":
            self.take("=")
            left = "(" + left + " = " + self.app() + ")"
        if self.peek() in ("->", "→"):
            self.take()
            left = "(" + left + " → " + self.expr() + ")"
        return left

    def app(self):
        atoms = []
        while self.peek() not in ("", ")", ":", ",", "=", "->", "→", "=>"):
            t = self.take()
            if t == "(":
                atoms.append(self.expr())
                self.take(")")
            elif t in ("Prop", "Type") or t.isdecimal():
                atoms.append(t)
            else:
                parts = t.split(".")
                require(all(IDENT.fullmatch(p) for p in parts) and t not in RESERVED,
                        "expected a constant or variable")
                atoms.append(".".join("«" + p + "»" for p in parts))
        require(atoms, "empty expression")
        return atoms[0] if len(atoms) == 1 else "(" + " ".join(atoms) + ")"


def render(source):
    parser = Expr(source)
    result = parser.expr()
    require(not parser.peek(), "unexpected trailing expression")
    return result


@functools.lru_cache(maxsize=1)
def checker():
    lean = shutil.which("lean")
    require(lean, "Lean is required for proof checking")
    proc = subprocess.run([lean, "--print-prefix"], cwd=ROOT, capture_output=True, text=True, timeout=15)
    require(proc.returncode == 0, "cannot locate the project's installed Lean toolchain")
    binary = Path(proc.stdout.strip()) / "bin/lean"
    version = subprocess.check_output([binary, "--version"], text=True, timeout=10).strip()
    # Lean's banner also contains the host architecture. Pin the compiler commit across platforms.
    commit = re.search(r"commit ([0-9a-f]+)", version)
    require(commit, "Lean must report its toolchain commit")
    return str(binary), "Init/" + commit[1] + "/no-axioms/v1"


@functools.lru_cache(maxsize=512)
def check(goal, term=None, domain=None, arg=None, public_type=None, apply=False, definitions=(), aliases=()):
    prefix = "" if domain is None else "let arg : " + render(domain) + " := " + render(arg) + "; "
    source = "import Init\nset_option autoImplicit false\nset_option maxHeartbeats 50000\n"
    def bindings(items):
        return "".join("let «"+name+"» := PuddingCupsRef_"+key+"; " for name,key in items)
    for key,typ,value,deps in definitions:
        name="PuddingCupsRef_"+key
        if value is None:
            source+="def "+name+" : Sort _ := "+render(typ)+"\n"
        else:
            source+="def "+name+" : "+render(typ)+" := "+bindings(deps)+render(value)+"\n"
    source += "def PuddingCupsGoal : Sort _ := " + prefix + render(goal) + "\n#print axioms PuddingCupsGoal\n"
    if term is not None:
        answer = bindings(aliases)+render(term)
        if public_type is not None:
            source += "def PuddingCupsPublished : " + render(public_type) + " := " + answer + "\n"
            answer = "PuddingCupsPublished arg" if apply else "PuddingCupsPublished"
        source += "def PuddingCupsAnswer : PuddingCupsGoal := " + prefix + answer + "\n#print axioms PuddingCupsAnswer\n"
    binary, _ = checker()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Check.lean"
        path.write_text(source)
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
        r = subprocess.run([binary, "-M512", "-j1", str(path)], cwd=tmp,
                           env=env, capture_output=True, text=True, timeout=10)
    expected = ["PuddingCupsGoal"] + (["PuddingCupsAnswer"] if term is not None else [])
    require(r.returncode == 0 and all("'" + n + "' does not depend on any axioms" in r.stdout
                                       for n in expected), "Lean rejected the expression or its axioms")


def record(user, kind, **fields):
    return signed(user, "pudding-cups.proof.v1." + kind, dict(fields, key=user["pub"], env=checker()[1]))


def verify(kind, obj, uid=None):
    body = obj["body"]
    require(body["env"] == checker()[1], "incompatible Lean proof environment")
    verify_signature(body, obj["signature"], uid or identity_id(body["key"]), "pudding-cups.proof.v1." + kind)
    return body


def rid(obj):
    return digest(pack(obj))


def publish(db, user, folder, obj, name=None):
    store(db, user["id"], PREFIX + folder + "/" + (name or rid(obj)), pack(obj))


def local_records(db, owner, folder, replicas=False):
    rows = db.execute("SELECT path,data FROM files JOIN objects USING(hash) WHERE owner=? AND "
                      "(path LIKE ? OR path LIKE ?)", (owner, PREFIX + folder + "/%",
                      "seeds/%/" + PREFIX + folder + "/%" if replicas else ""))
    return [json.loads(raw) for _, raw in rows]


def get_open(db, owner, bid):
    require(isinstance(bid, str) and DIGEST.fullmatch(bid), "invalid bounty ID")
    row = db.execute("SELECT data FROM files JOIN objects USING(hash) WHERE owner=? AND path=?",
                     (owner, PREFIX + "open/" + bid)).fetchone()
    require(row, "bounty is closed or unknown")
    obj = json.loads(row[0])
    require(rid(obj) == bid, "incorrect bounty ID")
    return obj


def verify_bounty(obj, owner=None):
    body = verify("bounty", obj, owner)
    require(type(body["reward"]) is int and type(body["fee"]) is int and
            0 <= body["fee"] <= body["reward"] and 0 < body["reward"] <= 2**63-1, "invalid reward")
    require((body["domain"] is None) == (body["arg"] is None), "supply both domain and argument")
    return body


def check_result(body, term, public_type=None, apply=False):
    require(not apply or body["domain"] is not None, "application needs a bounty input")
    check(body["goal"], term, body["domain"], body["arg"], public_type, apply)


def validate_response(bounty, response):
    bid = rid(bounty)
    b = verify_bounty(bounty)
    r = verify("response", response)
    require(r["bounty"] == bid, "response is for a different bounty")
    provider = identity_id(r["key"])
    if r["mode"] == "public":
        offer = verify("term", r["offer"])
        require(type(r["apply"]) is bool, "invalid public response")
        check_result(b, offer["term"], offer["type"], r["apply"])
        return identity_id(offer["key"]), provider
    require(r["mode"] == "private" and b["domain"] is not None, "invalid response mode")
    token(r["handler"])
    check_result(b, r["term"])
    return provider, None


def save_response(user, response):
    bid = response["body"]["bounty"]
    with database() as db:
        bounty = get_open(db, user["id"], bid)
    validate_response(bounty, response)
    with database(True) as db:
        get_open(db, user["id"], bid)
        db.execute("INSERT OR IGNORE INTO proof_private VALUES(?,?,?,?)",
                   (user["id"], "response", rid(response), pack(response).decode()))
    return rid(response)


def post(origin, endpoint, data):
    return cup_events.call(origin,"proof."+endpoint,data,LIMIT)


def invoke_local(user, name, bounty):
    b = verify_bounty(bounty)
    with database() as db:
        row = db.execute("SELECT data FROM proof_private WHERE owner=? AND kind='handler' AND id=?",
                         (user["id"], token(name))).fetchone()
    require(row, "handler is unavailable on this provider")
    config = json.loads(row[0])
    require(b["domain"] is not None and render(b["domain"]) == render(config["domain"]) and
            render(b["goal"]) == render(config["goal"]), "handler interface mismatch")
    check_result(b, None)
    # Only the operator can bind a local executable. Its only input is JSON via stdin.
    proc = subprocess.run([config["program"]], input=pack({"argument": b["arg"], "domain": b["domain"],
                          "goal": b["goal"], "bounty": rid(bounty)}), capture_output=True, timeout=8)
    require(proc.returncode == 0 and len(proc.stdout) <= 8192, "provider handler failed")
    term = json.loads(proc.stdout)["term"]
    check_result(b, term)
    return record(user, "response", bounty=rid(bounty), mode="private", handler=name, term=term)


def handle_post(handler):
    try:
        size = int(handler.headers.get("Content-Length", 0))
        require(0 < size <= LIMIT, "invalid message size")
        handler.connection.settimeout(10)
        event = cup_events.event("proof."+handler.path.rsplit("/",1)[1],json.loads(handler.rfile.read(size)))
        data = pack(cup_events.dispatch(handler.server,event))
    except PEER_ERRORS:
        return handler.send_error(400, "Invalid proof request")
    handler.send_response(200)
    handler.send_header("Content-Type", "application/json")
    handler.send_header("Content-Length", str(len(data)))
    handler.end_headers()
    handler.wfile.write(data)


def advertised(uid, origin, folders):
    index = verify_manifest(cup_events.call(origin,"inventory.get",{}), uid)
    for path, h in index.items():
        for folder, kind in folders.items():
            if path.startswith(PREFIX + folder + "/"):
                raw = cup_events.object_bytes(origin,h,LIMIT)
                require(digest(raw) == h, "incorrect advertisement digest")
                obj = json.loads(raw)
                verify(kind, obj, uid)
                yield folder, obj


def forward_once(user, cache):
    with database() as db:
        peers = seeds(db, user["id"])
        offers = local_records(db, user["id"], "terms", replicas=True)
    jobs = []
    for uid, url in peers.items():
        try:
            for folder, obj in advertised(uid, url, {"open": "bounty", "terms": "term"}):
                if folder == "open":
                    jobs.append((url, obj))
                else:
                    offers.append(obj)
        except PEER_ERRORS as error:
            print("pudding-cups: proof peer", uid, error, file=sys.stderr)
    sent = []
    for url, bounty in jobs:
        b = verify_bounty(bounty)
        for offer in offers:
            pair = (rid(bounty), rid(offer))
            if pair in cache:
                continue
            try:
                t = verify("term", offer)
                apply = False
                try:
                    check_result(b, t["term"], t["type"])
                except ValueError:
                    if b["domain"] is None:
                        raise
                    apply = True
                    check_result(b, t["term"], t["type"], apply)
            except (ValueError, subprocess.TimeoutExpired):
                cache.add(pair)
                continue
            response = record(user, "response", mode="public", bounty=pair[0], offer=offer, apply=apply)
            try:
                result = post(url, "submit", response)
                require(result["response"] == rid(response), "wrong response receipt")
                cache.add(pair)
                sent.append(rid(response))
            except PEER_ERRORS as error:
                print("pudding-cups: referral delivery:", error, file=sys.stderr)
    return sent


def forward_loop(user, stop):
    cache = set()
    while not stop.is_set():
        try:
            if len(cache) > 8192:
                cache.clear()
            forward_once(user, cache)
        except PEER_ERRORS as error:
            print("pudding-cups: forwarding:", error, file=sys.stderr)
        stop.wait(15)


def arguments(subs):
    specs = {"bounty": ["goal"], "term": ["type", "term"], "board": [], "forward": [],
             "handler": ["name", "domain", "goal", "program"], "invoke": ["bounty", "peer", "handler"],
             "responses": ["bounty"], "accept": ["bounty", "response"]}
    for name, params in specs.items():
        parser = subs.add_parser(name)
        parser.set_defaults(proof_action=True)
        for arg in params:
            parser.add_argument(arg)
        if name == "bounty":
            parser.add_argument("--reward", required=True, type=int)
            parser.add_argument("--fee", default=0, type=int)
            parser.add_argument("--domain")
            parser.add_argument("--arg")
        if name == "board":
            parser.add_argument("--peer")


def command(a, user):
    uid = user["id"]
    if a.cmd == "bounty":
        import groups
        with database(True) as db:
            cup = groups.service_group(db, user, "proof-requests")
        obj = record(user, "bounty", cup=cup, goal=a.goal, reward=a.reward, fee=a.fee, domain=a.domain,
                     arg=a.arg, nonce=secrets.token_hex(16))
        b = verify_bounty(obj)
        check_result(b, None)
        with database(True) as db:
            publish(db, user, "open", obj)
        print(rid(obj))
    elif a.cmd == "term":
        check(a.type, a.term)
        obj = record(user, "term", type=a.type, term=a.term)
        with database(True) as db:
            publish(db, user, "terms", obj)
        print(rid(obj))
    elif a.cmd == "handler":
        token(a.name)
        check("(forall (arg : " + a.domain + "), " + a.goal + ")")
        path = Path(a.program).resolve()
        require(path.is_file() and os.access(path, os.X_OK), "expected a local executable")
        config = {"domain": a.domain, "goal": a.goal, "program": str(path)}
        obj = record(user, "handler", name=a.name, domain=a.domain, goal=a.goal)
        with database(True) as db:
            db.execute("INSERT OR REPLACE INTO proof_private VALUES(?,?,?,?)",
                       (uid, "handler", a.name, pack(config).decode()))
            publish(db, user, "handlers", obj, a.name)
            db.execute("DELETE FROM files WHERE owner=? AND path=?",
                       (uid, PREFIX + "inactive-handlers/" + a.name))
        print(a.name)
    elif a.cmd == "board":
        folders = {"open": "bounty", "handlers": "handler", "closed": "acceptance"}
        with database() as db:
            peers = seeds(db, uid)
            records = [] if a.peer else [(f, o) for f in folders for o in local_records(db, uid, f)]
        if a.peer:
            require(a.peer in peers, "configure this peer with seed")
            records = list(advertised(a.peer, peers[a.peer], folders))
        print(json.dumps([{"id": rid(o), "kind": f, "body": o["body"]} for f, o in records]))
    elif a.cmd == "forward":
        print(json.dumps(forward_once(user, set())))
    elif a.cmd == "invoke":
        with database() as db:
            bounty = get_open(db, uid, a.bounty)
            url = seeds(db, uid).get(a.peer)
        require(url, "configure this provider with seed")
        result = post(url, "invoke", {"handler": token(a.handler), "bounty": bounty})
        r = verify("response", result, a.peer)
        require(r["bounty"] == a.bounty and r["mode"] == "private" and r["handler"] == a.handler,
                "unexpected handler response")
        print(save_response(user, result))
    elif a.cmd == "responses":
        with database() as db:
            rows = db.execute("SELECT id,data FROM proof_private WHERE owner=? AND kind='response'", (uid,))
            print(json.dumps([{"id": k, "response": json.loads(data)} for k, data in rows
                              if json.loads(data)["body"]["bounty"] == a.bounty]))
    elif a.cmd == "accept":
        with database(True) as db:
            bounty = get_open(db, uid, a.bounty)
            row = db.execute("SELECT data FROM proof_private WHERE owner=? AND kind='response' AND id=?",
                             (uid, a.response)).fetchone()
            require(row, "unknown response")
            response = json.loads(row[0])
            require(rid(response) == a.response, "invalid response hash")
            author, referrer = validate_response(bounty, response)
            b = bounty["body"]
            fee = b["fee"] if referrer else 0
            receipt = record(user, "acceptance", bounty=a.bounty, response=a.response, author=author,
                             author_credit=b["reward"] - fee, referrer=referrer, referral_credit=fee)
            publish(db, user, "closed", receipt, a.bounty)
            publish(db, user, "requests", bounty)
            db.execute("DELETE FROM files WHERE owner=? AND path=?", (uid, PREFIX + "open/" + a.bounty))
        print(json.dumps(receipt))
