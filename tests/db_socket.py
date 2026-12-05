"""Run from the repository root with lake env python3 tests/db_socket.py."""
import concurrent.futures
import itertools
import json
import os
import random
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"


def brute_force(facts, rules):
    """An independent reference: try every assignment of every constant until nothing changes."""
    facts = set(facts)
    domain = {v for _, args in facts for v in args}
    domain |= {t for head, body in rules for _, terms in [head, *body] for t in terms if not isinstance(t, str)}
    while True:
        new = set()
        for head, body in rules:
            names = sorted({t for _, terms in body for t in terms if isinstance(t, str)})
            for values in itertools.product(sorted(domain), repeat=len(names)):
                env = dict(zip(names, values))
                inst = lambda atom: (atom[0], tuple(env.get(t, t) for t in atom[1]))
                if all(inst(a) in facts for a in body):
                    new.add(inst(head))
        if new <= facts:
            return facts
        facts |= new


def datalog_checks(request, change, token, visitor, program, aliases):
    def run(program, auth=token, **options):
        return request(op="query", token=auth, language="datalog", spec=program, aliases=aliases, **options)

    def edges(pairs, scope):
        head = request(op="read", token=token)["commit"]["id"]
        old = {c["scope"]: c["add"] for c in request(op="read", token=token)["commit"]["changes"]}
        everything = [e for values in old.values() for e in values if isinstance(e, dict) and "Edge.mk" in e]
        # Remove earlier edges first, so each check starts from exactly these pairs.
        for name, values in old.items():
            gone = [e for e in values if e in everything]
            if gone:
                head = change(head, {name: ([], gone)})["id"]
        added = change(head, {scope: ([{"Edge.mk": dict(src=a, dst=b)} for a, b in pairs], [])})
        assert "id" in added, added

    edges([(i, i + 1) for i in range(200)], "data")
    result = run(program)
    expected = {(i, j) for i in range(200) for j in range(i + 1, 201)}
    assert len(result["rows"]) == len(expected) and {tuple(r) for r in result["rows"]} == expected

    rng = random.Random(7)
    arity = dict(edge=2, p=2, q=1, r=3)
    for trial in range(60):
        pairs = {(rng.randrange(4), rng.randrange(4)) for _ in range(rng.randrange(1, 7))}
        edges(sorted(pairs), "public")
        rules = []
        # Every derived relation appears as a head, so that any body may use it.
        for name in ["p", "q", "r"] + rng.choices(["p", "q", "r"], k=rng.randrange(4)):
            body = []
            for relation in rng.choices(["edge", "edge", "p", "q", "r"], k=rng.randrange(4)):
                body.append((relation, tuple(rng.choice(["$x", "$y", "$z", rng.randrange(5)])
                                             for _ in range(arity[relation]))))
            bound = [t for _, terms in body for t in terms if isinstance(t, str)]
            rules.append(((name, tuple(rng.choice(bound + [rng.randrange(5)]) for _ in range(arity[name]))), body))
        model = brute_force({("edge", p) for p in pairs}, rules)
        atom = lambda a: dict(relation=a[0], terms=list(a[1]))
        for output in arity:
            spec = dict(program, output=output,
                        rules=[dict(head=atom(h), body=[atom(a) for a in body]) for h, body in rules])
            expected = {args for relation, args in model if relation == output}
            for auth in (token, visitor):
                rows = run(spec, auth)["rows"]
                assert len(rows) == len(expected) and {tuple(r) for r in rows} == expected, (trial, pairs, rules)

    # A reader's lookups must not reach private objects, even by following an edge directly.
    edges([(1, 2)], "public")
    head = request(op="read", token=token)["commit"]["id"]
    head = change(head, {"private": ([{"Edge.mk": dict(src=71, dst=72)}], [])})["id"]
    direct = dict(sources=[], output="out",
                  rules=[dict(head=dict(relation="out", terms=["$x"]), body=[dict(relation=".src", terms=["$e", "$x"])])])
    assert sorted(r[0] for r in run(direct)["rows"]) == [1, 71]
    assert run(direct, visitor)["rows"] == [[1]]
    guess = dict(direct, rules=[dict(head=dict(relation="out", terms=["$x"]), body=[
        dict(relation=".dst", terms=[{"Edge.mk": dict(src=71, dst=72)}, "$x"])])])
    assert run(guess)["rows"] == [[72]] and run(guess, visitor)["rows"] == []

    # Pointers move in the same transactions, and can be read by scope.
    def move(base, scope, target):
        return request(op="commit", token=token, transaction=dict(
            base=base, message="move", changes=[], moves=[dict(scope=scope, name="home", target=target)]))

    page = dict(value={"Note.mk": dict(text="hi")}, layout="  -- comment")
    head = move(move(head, "public", page)["id"], "private", page)["id"]
    read = lambda auth, scope, **options: request(op="pointer", token=auth, scope=scope, name="home", **options)
    assert read(visitor, "public")["target"] == page and read(token, "private")["target"] == page
    assert read(visitor, "private")["error"] == "forbidden"
    moved = move(head, "public", dict(value="other"))["id"]
    assert move(head, "public", dict(value="rival"))["error"] == "conflict"
    assert read(visitor, "public")["target"]["value"] == "other"
    assert read(visitor, "public", commit=head)["target"] == page
    assert "id" in move(moved, "public", None) and read(visitor, "public")["target"] is None

    # Readers have a budget. Administrators do not. Going over it never returns partial results.
    edges([(i, j) for i in range(15) for j in range(15)], "public")
    names = ["$a", "$b", "$c", "$d", "$e", "$f"]
    path = [dict(relation="edge", terms=list(p)) for p in zip(names, names[1:])]
    costly = dict(program, output="found", rules=[dict(head=dict(relation="found", terms=["$a"]), body=path)])
    refused = run(costly, visitor)
    assert refused["error"] == "invalid_query" and "limit" in refused["detail"] and "rows" not in refused
    edges([], "data")


def places_checks(request, token, visitor, cli, site):
    """The socket asks the same rule as the site about each place a change lands in."""
    def move(auth, scope, name, target):
        base = request(op="read", token=token)["commit"]["id"]
        return request(op="commit", token=auth, transaction=dict(
            base=base, message="place", changes=[], moves=[dict(scope=scope, name=name, target=target)]))

    page = dict(value={"Note.mk": dict(text="mine")})
    assert move(visitor, "data", "x", page)["error"] == "forbidden"
    # A reader may put pages in her own namespace, as on the site, and nowhere else.
    assert "id" in move(visitor, "public", "visitor/mine.html", page)
    assert move(visitor, "public", "about.html", page)["error"] == "forbidden"
    # An administrator may not write in someone else's namespace, as on the site.
    assert move(token, "public", "visitor/mine.html", None)["error"] == "forbidden"
    assert "id" in move(visitor, "public", "visitor/mine.html", None)
    # A notebook's rows are its editors'; its sharing state is nobody's to write directly.
    assert "id" in move(token, "notes/visitor/n", "row/a", page)
    assert move(token, "notes/visitor/n", "meta/proposal", page)["error"] == "forbidden"
    assert move(visitor, "notes/visitor/n", "row/b", page)["error"] == "forbidden"
    # Administrators choose what others read through the socket. By default, only public pages.
    read = lambda: request(op="pointer", token=visitor, scope="notes/visitor/n", name="row/a")
    assert read()["error"] == "forbidden"
    policy = dict(sources=[dict(relation="asker", type="Asker", fields=[".login"]),
                           dict(relation="scope", type="Scope", fields=[".name", ".space"])],
                  rules=[dict(head=dict(relation="ok", terms=["public"]), body=[]),
                         dict(head=dict(relation="ok", terms=["$s"]),
                              body=[dict(relation="asker", terms=["$l"]), dict(relation="scope", terms=["$s", "$l"])])],
                  output="ok")
    (site / "policy.json").write_text(json.dumps(policy))
    cli("read-policy", "set", "policy.json")
    assert read()["target"]["value"] == page["value"]
    assert request(op="pointer", token=visitor, scope="private", name="home")["error"] == "forbidden"
    cli("read-policy", "reset")
    assert read()["error"] == "forbidden"


def grant_checks(request, sql, token, visitor):
    """A grant is a token that can do only part of what its account can, and no more."""
    def commit(auth, scope, value):
        base = request(op="read", token=token)["commit"]["id"]
        return request(op="commit", token=auth, transaction=dict(
            base=base, message="grant", changes=[dict(scope=scope, add=[value], remove=[])]))

    people = len(sql("select * from Person")["rows"])
    assert people == 3
    ops = ["query", "commit", "grant", "revoke"]
    data = request(op="grant", token=token, read=["data"], write=["data"], ops=ops, seconds=600)["token"]
    assert "id" in commit(data, "data", 900)
    assert commit(data, "public", 901)["error"] == "forbidden"
    assert commit(data, "elsewhere", 901)["error"] == "forbidden"
    assert len(sql("select * from Person", auth=data)["rows"]) == people
    assert request(op="pointer", token=data, scope="public", name="home")["error"] == "forbidden"
    assert request(op="read", token=data)["error"] == "forbidden"
    # A grant made from a grant is narrower still: it cannot add the public scope back.
    narrow = request(op="grant", token=data, read=["data", "public"], ops=["query"])["token"]
    assert len(sql("select * from Person", auth=narrow)["rows"]) == people
    assert commit(narrow, "data", 902)["error"] == "forbidden"
    # The public scope is not in its reads, though the account may read it.
    assert "id" in commit(token, "public", {"Person.mk": dict(id=9, age=9, name="P")})
    assert len(sql("select * from Person")["rows"]) == people + 1
    assert len(sql("select * from Person", auth=narrow)["rows"]) == people
    # A reader's grant cannot add to what the reader may do.
    reader = request(op="grant", token=visitor, read=["data"], write=["data"])["token"]
    assert sql("select * from Person", auth=reader)["rows"] == []
    assert commit(reader, "data", 903)["error"] == "forbidden"
    # Revoking a grant ends it, and the grants made from it.
    assert request(op="revoke", token=data)["revoked"]
    assert sql("select * from Person", auth=data)["error"] == "unauthorized"
    assert sql("select * from Person", auth=narrow)["error"] == "unauthorized"
    return reader


def check_site(site):
    password = secrets.token_urlsafe(24)

    def cli(*args, **kwargs):
        return subprocess.run([BIN / "pudding", *args], cwd=site, check=True,
                              capture_output=True, text=True, timeout=20, **kwargs)

    for user, role in [("owner", "admin"), ("visitor", "reader")]:
        cli("user", "add", user, role, input=password + "\n")

    def start():
        return subprocess.Popen([BIN / "pudding-db"], cwd=site, stdout=subprocess.PIPE,
                                text=True, env=dict(os.environ, PUDDING_DB_LISTEN_PORT="0"))

    def request(**fields):
        return frame(json.dumps(fields).encode())

    def frame(body):
        with socket.create_connection(("127.0.0.1", port), timeout=12) as client:
            client.sendall(struct.pack(">I", len(body)) + body)
            with client.makefile("rb") as stream:
                length, = struct.unpack(">I", stream.read(4))
                return json.loads(stream.read(length))

    def change(base, edits, strict=False):
        return request(op="commit", token=token, transaction=dict(base=base, message="test",
                       changes=[dict(scope=k, add=add, remove=remove)
                                for k, (add, remove) in edits.items()],
                       strict=strict))

    def race(base, left, right):
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(change, base, edit) for edit in [left, right]]
            return [job.result() for job in jobs]

    # These are the patterns a Lean client computes from its types.
    person = dict(shapes=[dict(sum=dict(ctors=[["Person.mk", [["age", 1], ["id", 1], ["name", 2]]]])), "nat", "str"], refined=False)
    edge = dict(shapes=[dict(sum=dict(ctors=[["Edge.mk", [["dst", 1], ["src", 1]]]])), "nat"],
                refined=False)
    aliases = [["Person", person], ["Edge", edge]]

    def sql(spec, mode="execute", auth=None, **options):
        return request(op="query", token=auth or token, language="sql", spec=spec, mode=mode,
                       aliases=aliases, **options)

    server = start()
    try:
        port = int(server.stdout.readline().strip().rsplit(":", 1)[1])
        # More than the server's 32 connection slots, covering successes and failures.
        for _ in range(40):
            assert request(op="read")["error"] == "unauthorized"
            assert frame(b"{bad")["error"] == "request_failed"
        assert frame(b"[" * 8_000_000)["error"] == "request_failed"
        token = request(op="login", login="owner", password=password)["token"]
        visitor = request(op="login", login="visitor", password=password)["token"]
        assert request(op="read", token=visitor)["error"] == "forbidden"
        base = request(op="read", token=token)["commit"]["id"]
        seeded = change(base, {"A": ([0], [])})["id"]
        results = race(seeded, {"A": ([1], [0])}, {"A": ([2], [0]), "Unused": ([True], [])})
        winner, = [r["id"] for r in results if "id" in r]
        loser, = [r for r in results if "error" in r]
        assert loser == dict(error="conflict", detail=dict(head=winner, scopes=["A"]))
        first = request(op="read", token=token)["commit"]["changes"]
        assert (len(first) == 2) == (first[0]["add"] == [2])
        # Additions to one scope merge, and edits with the same result converge.
        assert all("id" in r for r in race(winner, {"Merge": ([1], [])}, {"Merge": ([2], [])}))
        merged = {c["scope"]: c["add"] for c in request(op="read", token=token)["commit"]["changes"]}
        assert sorted(merged["Merge"]) == [1, 2]
        at = request(op="read", token=token)["commit"]["id"]
        same = {"Merge": ([3], [1])}
        assert len({r["id"] for r in race(at, same, same)}) == 1
        people = [{"Person.mk": dict(id=2, age=5, name="A")}, {"Person.mk": dict(id=1, age=4, name="B")},
                  {"Person.mk": dict(id=0, age=3, name="C")}]
        edges = [{"Edge.mk": dict(src=a, dst=b)} for a, b in [(1, 2), (2, 3), (3, 1)]]
        assert all("id" in r for r in race(winner, {"data": (people, [])}, {"data": (edges, [])}))
        head = request(op="read", token=token)["commit"]["id"]
        assert change(winner, {"Other": ([3], [])}, strict=True)["error"] == "conflict"
        spec = "select .name, .age from Person where .age > $min order by .id"
        result = sql(spec, "analyze", params={"min": 3}, commit=head)
        assert result["rows"] == [dict(name="B", age=4), dict(name="A", age=5)], result
        assert (result["scanned"], result["returned"]) == (3, 2)
        deep = sql("select * from Person where .age = " + "[" * 8_000_000, auth=visitor)
        assert deep["error"] == "invalid_query"
        assert "rows" not in sql(spec, "explain", params={"min": 3})
        assert sql(spec, params={"min": 3}, commit=base)["rows"] == []
        assert sql("select * from Person", auth=visitor)["rows"] == []
        assert sql("select * from Unbound")["error"] == "invalid_query"
        by_type = request(op="query", token=token, language="type", spec=person)["rows"]
        assert sorted(p["Person.mk"]["name"] for p in by_type) == ["A", "B", "C"]
        assert request(op="query", token=visitor, language="type", spec=person)["rows"] == []
        # A pattern with a different field type matches nothing.
        wrong = dict(shapes=person["shapes"][:2] + ["nat"], refined=False)
        assert request(op="query", token=token, language="type", spec=wrong)["rows"] == []
        assert request(op="commit", token=visitor)["error"] == "invalid_transaction"
        places_checks(request, token, visitor, cli, site)

        def atom(relation, *terms):
            return dict(relation=relation, terms=terms)

        program = dict(sources=[dict(relation="edge", type="Edge", fields=[".src", ".dst"])],
                       rules=[dict(head=atom("reach", "$x", "$y"), body=[atom("edge", "$x", "$y")]),
                              dict(head=atom("reach", "$x", "$z"),
                                   body=[atom("reach", "$x", "$y"), atom("edge", "$y", "$z")])],
                       output="reach")
        result = request(op="query", token=token, language="datalog", mode="analyze",
                         spec=program, aliases=aliases)
        assert sorted(result["rows"]) == [[a, b] for a in range(1, 4) for b in range(1, 4)], result
        assert result["steps"] > 0
        datalog_checks(request, change, token, visitor, program, aliases)
        reader_grant = grant_checks(request, sql, token, visitor)
        head = request(op="read", token=token)["commit"]["id"]
        server.terminate()
        server.wait(timeout=10)
        server = start()
        port = int(server.stdout.readline().strip().rsplit(":", 1)[1])
        assert request(op="read", token=token)["commit"]["id"] == head
        assert request(op="read", token=token, commit=base)["commit"]["changes"] == []
        # The command line's remote commits can use a grant that does only what an import needs.
        importer = request(op="grant", token=token, ops=["read", "pointers", "commit"])["token"]
        (site / "token").write_text(importer)
        (site / "index.md.tpl").write_text("# Socket site\n")
        env = dict(os.environ, PUDDING_DB_PORT=str(port), PUDDING_DB_TOKEN_FILE=str(site / "token"))
        cli("import", env=env)
        pages = [v["Pudding.Page.mk"] for v in request(op="public", token=visitor)["values"] if "Pudding.Page.mk" in v]
        assert [p["title"] for p in pages] == ["Socket site"]
        assert request(op="public", token=reader_grant)["error"] == "forbidden"
        assert sql("select * from Person", auth=reader_grant)["rows"] == []
        cli("user", "disable", "visitor")
        assert request(op="public", token=visitor)["error"] == "unauthorized"
        # Changing an account ends its grants too.
        assert sql("select * from Person", auth=reader_grant)["error"] == "unauthorized"
    finally:
        server.terminate()
        server.wait(timeout=10)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_site(Path(tmp))
    print("Socket concurrency, history, queries, CMS import and authorization passed.")
