"""Run from the repository root with lake env python3 tests/db_socket.py."""
import concurrent.futures
import json
import os
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"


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
        assert request(op="commit", token=visitor)["error"] == "forbidden"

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
        assert result["rounds"] >= 2 and result["tupleComparisons"] > 0
        server.terminate()
        server.wait(timeout=10)
        server = start()
        port = int(server.stdout.readline().strip().rsplit(":", 1)[1])
        assert request(op="read", token=token)["commit"]["id"] == head
        assert request(op="read", token=token, commit=base)["commit"]["changes"] == []
        (site / "token").write_text(token)
        (site / "index.md.tpl").write_text("# Socket site\n")
        env = dict(os.environ, PUDDING_DB_PORT=str(port), PUDDING_DB_TOKEN_FILE=str(site / "token"))
        cli("import", env=env)
        assert request(op="public", token=visitor)["values"][0]["Pudding.Page.mk"]["title"] == "Socket site"
        cli("user", "disable", "visitor")
        assert request(op="public", token=visitor)["error"] == "unauthorized"
    finally:
        server.terminate()
        server.wait(timeout=10)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_site(Path(tmp))
    print("Socket concurrency, history, queries, CMS import and authorization passed.")
