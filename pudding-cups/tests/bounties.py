"""Exercise signed proof referrals and local-only handlers across three peers."""
import json
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen
import tempfile
import time

from identities import cli, server, inventory


def test_proofs():
    with tempfile.TemporaryDirectory() as tmp:
        ask, author, relay = (Path(tmp) / s for s in ("requester", "author", "referrer"))
        for p in (ask, author, relay):
            p.mkdir()
        identify = lambda p: json.loads(cli(p, "status"))["id"]
        requester, provider, referrer = map(identify, (ask, author, relay))
        goal = "forall (P : Prop), P -> P"
        bid = cli(ask, "bounty", goal, "--reward", "50", "--fee", "3")
        cli(author, "term", goal, "fun P => fun p => p")
        cli(author, "term", "False", "True.intro", success=False)
        cli(author, "term", "False", "sorryAx False True", success=False)
        cli(author, "term", "True", "by exact True.intro", success=False)
        cli(ask, "bounty", "True", "--reward", "1", "--fee", "2", success=False)
        script = author / "private-prover"
        script.write_text('#!/usr/bin/env python3\nimport json,sys\nr=json.load(sys.stdin)\n'
                          'print(json.dumps({"term":"Eq.refl arg" if r["argument"]=="3" else "False"}))\n')
        script.chmod(0o700)
        cli(author, "handler", "equal", "Nat", "arg = 3", str(script))
        applied = cli(ask, "bounty", "Nat", "--domain", "Nat", "--arg", "3", "--reward", "2")
        cli(author, "term", "Nat -> Nat", "Nat.succ")
        private = cli(ask, "bounty", "arg = 3", "--domain", "Nat", "--arg", "3", "--reward", "20")
        bad = cli(ask, "bounty", "arg = 3", "--domain", "Nat", "--arg", "4", "--reward", "1")
        with server(ask, "default",serve_proofs=True) as ask_url, server(author, "default",serve_proofs=True) as author_url:
            cli(relay, "seed", requester, ask_url)
            cli(relay, "seed", provider, author_url)
            cli(ask, "seed", provider, author_url)
            with server(relay, "default", forward=True):
                for _ in range(35):
                    replies = json.loads(cli(ask, "responses", bid))
                    if replies:
                        break
                    time.sleep(.3)
                assert len(replies) == 1
            # One round also finds a public function whose application has the target type.
            cli(relay, "forward")
            applied_responses = json.loads(cli(ask, "responses", applied))
            match = next(r for r in applied_responses if r["response"]["body"]["apply"])
            cli(ask, "accept", applied, match["id"])
            response = replies[0]
            changed = json.loads(json.dumps(response["response"]))
            changed["body"]["bounty"] = bad
            req = Request(ask_url + "/proof/submit", data=json.dumps(changed).encode())
            try:
                urlopen(req, timeout=5).close()
            except HTTPError as e:
                assert e.code == 400
            else:
                raise AssertionError("accepted a response whose signed bounty ID was altered")
            public = json.loads(cli(ask, "accept", bid, response["id"]))["body"]
            assert (public["author"], public["referrer"]) == (provider, referrer)
            assert (public["author_credit"], public["referral_credit"]) == (47, 3)
            cli(ask, "accept", bid, response["id"], success=False)
            cli(ask, "invoke", bad, provider, "equal", success=False)
            rid = cli(ask, "invoke", private, provider, "equal")
            r = json.loads(cli(ask, "responses", private))[0]["response"]["body"]
            assert r["term"] == "Eq.refl arg" and r["bounty"] == private
            assert rid not in inventory(ask_url)["files"].values()
            receipt = json.loads(cli(ask, "accept", private, rid))["body"]
            assert receipt["author_credit"] == 20 and receipt["referrer"] is None
            adverts = json.loads(cli(ask, "board", "--peer", provider))
            assert all(str(script) not in str(a) for a in adverts)
            assert any(a["kind"] == "handlers" for a in adverts)
            assert all("private-prover" not in path for path in inventory(author_url)["files"])
            board = json.loads(cli(ask, "board"))
            assert {b["id"] for b in board if b["kind"] == "open"} == {bad}
            cli(ask, "export", "backup")
            restored = Path(tmp) / "restored"
            restored.mkdir()
            cli(restored, "import", str(ask / "backup"))
            assert json.loads(cli(restored, "responses", private))[0]["id"] == rid
    print("Passed automatic public referrals, private invocation, Lean verification, acceptance and backup.")


if __name__ == "__main__":
    test_proofs()
