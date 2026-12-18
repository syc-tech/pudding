"""Exercise the packaged event API, relay persistence and receipt authority."""
import base64
import json
from pathlib import Path
import socket
import sqlite3
import struct
import sys
import tempfile
import time
from urllib.error import HTTPError

from identities import cli, server

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# Keys and signatures are the Lean program's work.
sys.pudding_cups_executable = str(Path(__file__).resolve().parents[2] / ".lake/build/bin/pudding-cups")
import pudding_cups
import cup_events as events


def test_mailbox():
    with tempfile.TemporaryDirectory() as temp:
        sender, relay, recipient, restored = [Path(temp)/name for name in ("sender","relay","recipient","restore")]
        for directory in (sender,relay,recipient,restored):
            directory.mkdir()
        alice, router, bob = [json.loads(cli(p,"status"))["id"] for p in (sender,relay,recipient)]
        content = b"private offline delivery\x00"
        (sender/"letter").write_bytes(content)
        def mail(project, *args):
            return json.loads(cli(project,"mail",*args))
        with socket.socket() as sock:
            sock.bind(("127.0.0.1",0))
            port = sock.getsockname()[1]
        with server(relay,"default",event_port=port) as origin:
            cli(recipient,"seed",router,origin)
            mail(recipient,"register",router)
            cli(sender,"seed",router,origin)
            mid = mail(sender,"send",router,bob,"letter")["id"]
            assert mail(sender,"status",router,mid)["state"] == "pending"
            with sqlite3.connect(relay/".pudding-cups/store.sqlite3") as db:
                raw, payload = db.execute("SELECT offer,payload FROM mail_pending").fetchone()
                assert content not in payload
            offer = json.loads(raw)
            duplicate = events.call(origin,"mail.offer",{"signed":offer,"bytes":base64.b64encode(payload).decode()})
            assert duplicate["id"] == mid and duplicate["state"] == "pending"
            events.verify_pending(duplicate,router,mid)
            with sqlite3.connect(sender/".pudding-cups/store.sqlite3") as db:
                db.row_factory = sqlite3.Row
                user = db.execute("SELECT * FROM users").fetchone()
            for action,fields in (("get",dict(id=mid,until=int(time.time())+60)),
                                  ("receipt",dict(id=mid,hash=offer["body"]["hash"]))):
                signature = events.signed_mail(user,router,action,**fields)
                try:
                    events.call(origin,"mail."+action,{"signed":signature})
                except HTTPError as err:
                    assert err.code == 400
                else:
                    raise AssertionError("sender performed recipient action")
            with socket.create_connection(("127.0.0.1",port),timeout=5) as sock, sock.makefile("rb") as reader:
                for kind in ("inventory.get","ui.workspace"):
                    frame = pudding_cups.pack(events.event(kind,{}))
                    sock.sendall(struct.pack("!I",len(frame))+frame)
                    size, = struct.unpack("!I",reader.read(4))
                    reply = json.loads(reader.read(size))
                    if kind == "inventory.get":
                        assert pudding_cups.identity_id(reply["ok"]["inventory"]["key"]) == router
                    else:
                        assert "error" in reply
        with server(relay,"default") as origin:
            cli(recipient,"seed",router,origin)
            assert mail(recipient,"receive",router) == [mid]
            assert mail(recipient,"receive",router) == []
            cli(sender,"seed",router,origin)
            closed = mail(sender,"status",router,mid)
            assert closed["state"] == "received"
            retry = events.call(origin,"mail.receipt",{"signed":closed["receipt"]})
            assert retry == closed
            with sqlite3.connect(relay/".pudding-cups/store.sqlite3") as db:
                assert db.execute("SELECT count(*) FROM mail_pending").fetchone() == (0,)
                assert db.execute("SELECT count(*) FROM mail_log").fetchone() == (1,)
        cli(recipient,"export","backup")
        cli(restored,"import",str(recipient/"backup"))
        assert mail(restored,"inbox") == [mid]
        mail(restored,"save",mid,"saved")
        assert (restored/"saved").read_bytes() == content
    print("Verified offline encrypted mail, restart, proof authority, receipt retries, TCP isolation and backup.")


if __name__ == "__main__":
    test_mailbox()
