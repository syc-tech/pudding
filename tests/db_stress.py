"""Concurrent reads and writes, with servers killed while they work. Run from the repository root with
lake env python3 tests/db_stress.py. It takes about half a minute."""
import atexit, collections, concurrent.futures, errno, fcntl, json, os, random, socket, struct, subprocess, tempfile, threading, time
from pathlib import Path

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"
PASSWORD = "stress test password"


class Server:
    def __init__(self, site):
        self.site = site
        self.start()

    def start(self):
        env = dict(os.environ, PUDDING_DB_LISTEN_PORT="0")
        self.process = subprocess.Popen([BIN / "pudding-db"], cwd=self.site, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL, text=True, env=env)
        self.port = int(self.process.stdout.readline().strip().rsplit(":", 1)[1])

    def stop(self):
        self.process.kill()
        self.process.wait()

    def restart(self):
        self.stop()
        self.start()


def call(port, timeout=30, **fields):
    data = json.dumps(fields).encode()
    with socket.create_connection(("127.0.0.1", port), timeout=timeout) as c:
        # Close without waiting, so that many short connections do not use up the local ports.
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        c.sendall(struct.pack(">I", len(data)) + data)
        with c.makefile("rb") as r:
            return json.loads(r.read(struct.unpack(">I", r.read(4))[0]))


def site():
    folder = tempfile.TemporaryDirectory()
    subprocess.run([BIN / "pudding", "user", "add", "owner", "admin"], cwd=folder.name, input=PASSWORD + "\n",
                   text=True, check=True, capture_output=True)
    return folder


def waiting_writers():
    """Hold the database's lock, so that commits wait. Reads must still be answered at once. At most 64
    commits can wait, and the rest are told that the server is busy."""
    folder = site()
    server = Server(folder.name)
    atexit.register(server.stop)
    token = call(server.port, op="login", login="owner", password=PASSWORD)["token"]
    head = call(server.port, op="read", token=token)["commit"]["id"]
    lock = open(Path(folder.name) / ".pudding" / "history.lock", "a")
    fcntl.flock(lock, fcntl.LOCK_EX)
    pool = concurrent.futures.ThreadPoolExecutor(120)
    commits = [pool.submit(call, server.port, 60, op="commit", token=token,
                           transaction=dict(base=head, message="m", changes=[dict(scope="s", add=[i], remove=[])]))
               for i in range(80)]
    time.sleep(0.5)
    finished = [c.result() for c in commits if c.done()]
    assert len(finished) == 16 and all(r.get("error") == "busy" for r in finished), \
        "64 commits wait for the lock, and the rest are told at once that the server is busy"
    started = time.time()
    reads = [pool.submit(call, server.port, 10, op="read", token=token) for _ in range(20)]
    assert all("commit" in r.result() for r in reads), "reads failed"
    waited = time.time() - started
    assert waited < 5, f"reads waited {waited:.1f} s for writers"
    fcntl.flock(lock, fcntl.LOCK_UN)
    results = [c.result() for c in commits]
    applied = sorted(i for i, r in enumerate(results) if "id" in r)
    busy = [r for r in results if r.get("error") == "busy"]
    assert len(applied) == 64 and len(busy) == 16, results[:3]
    members = call(server.port, op="read", token=token)["commit"]["changes"][0]["add"]
    assert sorted(members) == applied, "every admitted commit is applied once, and no other"
    server.stop()
    folder.cleanup()
    return waited


def killed_servers(seconds):
    """Two servers share one database. Every commit puts one number in two scopes and a pointer, so a reader
    can tell if it ever sees part of a commit. Servers are killed with SIGKILL while they work."""
    folder = site()
    servers = [Server(folder.name), Server(folder.name)]
    atexit.register(lambda: [s.stop() for s in servers])
    token = call(servers[0].port, op="login", login="owner", password=PASSWORD)["token"]
    lost = (ConnectionError, OSError, struct.error, ValueError, json.JSONDecodeError)
    lock = threading.Lock()
    counts = collections.Counter()
    confirmed = []
    problems = []

    def request(**fields):
        return call(random.choice(servers).port, token=token, **fields)

    def version(commit=None):
        r = request(op="read", **({"commit": commit} if commit else {}))
        if "error" in r:
            raise AssertionError(r)
        c = r["commit"]
        scopes = {x["scope"]: x["add"] for x in c["changes"]}
        p = request(op="pointer", scope="a", name="p", commit=c["id"])
        if "error" in p:
            raise AssertionError(p)
        return c, scopes.get("a", []), scopes.get("b", []), p["target"] and p["target"]["value"]

    def whole(a, b, p):
        return a == b and len(a) <= 1 and (p is None) == (not a) and (not a or p == a[0])

    stop = time.time() + seconds

    def writer(k):
        n = k * 10 ** 6
        while time.time() < stop:
            time.sleep(random.uniform(0, 0.03))
            try:
                c, a, b, p = version()
                if not whole(a, b, p):
                    problems.append(("part of a commit", c["id"]))
                n += 1
                changes = [dict(scope=s, add=[n], remove=old) for s, old in (("a", a), ("b", b))]
                r = request(op="commit", transaction=dict(base=c["id"], message="m", changes=changes,
                                                          moves=[dict(scope="a", name="p", target=dict(value=n))]))
                with lock:
                    if "id" in r:
                        confirmed.append((r["id"], n))
                    elif r.get("error") == "conflict":
                        counts["conflicts"] += 1
                    else:
                        problems.append(r)
            except lost:
                with lock:
                    counts["cut off"] += 1

    def reader():
        while time.time() < stop:
            time.sleep(random.uniform(0, 0.03))
            try:
                c, a, b, p = version()
                if not whole(a, b, p):
                    problems.append(("part of a commit", c["id"]))
                with lock:
                    counts["reads"] += 1
            except lost:
                with lock:
                    counts["cut off"] += 1

    threads = [threading.Thread(target=writer, args=(k,)) for k in range(4)]
    threads += [threading.Thread(target=reader) for _ in range(4)]
    for t in threads:
        t.start()
    while time.time() < stop - 0.5:
        time.sleep(random.uniform(0.15, 0.5))
        random.choice(servers).restart()
        counts["kills"] += 1
    for t in threads:
        t.join()
    assert not problems, problems[:3]
    for commit, n in confirmed:
        _, a, b, p = version(commit)
        assert a == b == [n] and p == n, f"confirmed commit {commit} was lost or changed"
    history = []
    c, *_ = version()
    while True:
        history.append(c["id"])
        if not c["parent"] or set(c["parent"]) == {"0"}:
            break
        c, *_ = version(c["parent"])
    assert {i for i, _ in confirmed} <= set(history), "every confirmed commit is in one line of history"
    for s in servers:
        s.stop()
    folder.cleanup()
    return len(confirmed), counts


if __name__ == "__main__":
    waited = waiting_writers()
    print(f"With 64 commits waiting for the lock and 16 told that the server is busy, 20 reads took {waited:.2f} s.")
    n, counts = killed_servers(15)
    assert n > 50 and counts["kills"] > 10 and counts["reads"] > 50, (n, counts)
    print(f"Killed servers {counts['kills']} times: {n} confirmed commits kept, {counts['reads']} reads, "
          f"{counts['conflicts']} conflicts, nothing partial.")
