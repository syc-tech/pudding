"""Run after lake build. Uses only temporary projects and loopback sockets."""
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
from contextlib import contextmanager
from urllib.request import urlopen

EXE = Path(__file__).resolve().parents[2] / ".lake/build/bin/pudding-cups"
ENV = {k: v for k, v in os.environ.items() if k != "PUDDING_CUPS_IDENTITY"}
ENV["PUDDING_CUPS_NO_DEFAULT_PEER"] = "1"


def cli(project, *args, selection="", identity=None, success=True):
    env = ENV if identity is None else dict(ENV, PUDDING_CUPS_IDENTITY=identity)
    result = subprocess.run([EXE, *args], cwd=project, input=selection, env=env,
                            capture_output=True, text=True, timeout=15)
    assert (result.returncode == 0) == success, (args, result.stderr)
    return result.stdout.strip()


@contextmanager
def server(project, name, advertise=False, forward=False, stderr=None, sync_cups=False, serve_proofs=False, workspace=False, implicit=False, event_port=None):
    options = ["--advertise", "http://127.0.0.1:0"] if advertise else []
    if forward:
        options.append("--forward")
    if sync_cups:options.append("--sync-cups")
    if serve_proofs:options.append("--serve-proofs")
    if not implicit:options.append("serve")
    if event_port is not None:options.extend(["--event-port", str(event_port)])
    if workspace:options.append("--workspace")
    proc = subprocess.Popen([EXE, "--identity", name, "--port", "0", *options], cwd=project,
                            env=ENV, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            text=True, start_new_session=True, stderr=stderr)
    try:
        message = proc.stdout.readline()
        assert "listening" in message, message
        yield "http://" + message.split()[-1]
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
        proc.wait(timeout=5)


def inventory(url):
    with urlopen(url + "/inventory", timeout=5) as response:
        return json.load(response)["inventory"]


def test_process_identities():
    with tempfile.TemporaryDirectory() as temp:
        project = Path(temp)
        restored = project / "restored"
        restored.mkdir()
        cli(project, "new", "alice")
        (project / "note").write_bytes(b"Pudding Cups\x00")
        h = cli(project, "publish", "note", identity="alice")
        alice = json.loads(cli(project, "status", identity="alice"))
        with server(project, "alice") as first, server(project, "default") as second:
            assert inventory(first)["files"] == {"note": h}
            assert inventory(second)["files"] == {}
            assert cli(project, "pick", selection="1\n") == "alice"
            assert json.loads(cli(project, "status"))["name"] == "default"
            cli(project, "seed", alice["id"], first)
            cli(project, "sync", alice["id"])
            path = "seeds/" + alice["id"] + "/note"
            assert inventory(second)["files"] == {path: h}
            assert inventory(first)["files"] == {"note": h}
            cli(project, "--identity", "default", "export", "backup", identity="alice")
            cli(restored, "import", str(project / "backup"))
            assert json.loads(cli(restored, "status")) == json.loads(cli(project, "status"))
            cli(restored, "checkout", path)
            assert (restored / path).read_bytes() == b"Pudding Cups\x00"
            cli(restored, "checkout", path, success=False)
            assert inventory(first)["key"] != inventory(second)["key"]
        print("Passed process identity isolation, signed replication, and backup restoration.")


if __name__ == "__main__":
    test_process_identities()
