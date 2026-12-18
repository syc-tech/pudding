"""Check Lean's keys, signatures and signed JSON form against OpenSSH and Python, byte for byte."""
import base64
import json
import os
from pathlib import Path
import subprocess
import tempfile

EXE = Path(__file__).resolve().parents[2] / ".lake/build/bin/pudding-cups"


def lean(*args, data=b"", ok=True):
    proc = subprocess.run([EXE, "--internal-key", *args], input=data, capture_output=True, timeout=30)
    assert (proc.returncode == 0) == ok, (args, proc.returncode, proc.stderr)
    return proc.stdout


def ssh_string(data):
    return len(data).to_bytes(4, "big") + data


def openssh_private(seed, public):
    """The private key file OpenSSH reads, for a key Lean made."""
    blob = base64.b64decode(public.split()[1])
    raw = blob[-32:]
    inner = (b"\x01\x02\x03\x04" * 2 + ssh_string(b"ssh-ed25519") + ssh_string(raw) +
             ssh_string(seed + raw) + ssh_string(b""))
    inner += bytes(range(1, 8 - len(inner) % 8 + 1)) if len(inner) % 8 else b""
    body = (b"openssh-key-v1\0" + ssh_string(b"none") + ssh_string(b"none") + ssh_string(b"") +
            (1).to_bytes(4, "big") + ssh_string(blob) + ssh_string(inner))
    text = base64.b64encode(body).decode()
    return ("-----BEGIN OPENSSH PRIVATE KEY-----\n" +
            "\n".join(text[i:i + 70] for i in range(0, len(text), 70)) +
            "\n-----END OPENSSH PRIVATE KEY-----\n")


def lean_verify(namespace, public, signature, message, ok=True):
    data = str(len(signature)).encode() + b"\n" + signature + message
    lean("verify", namespace, public, data=data, ok=ok)


def test_signatures():
    seed_hex, public = lean("new").decode().split("\n")[:2]
    assert lean("public", data=seed_hex.encode() + b"\n").decode().strip() == public
    other = lean("new").decode().split("\n")[1]
    with tempfile.TemporaryDirectory() as tmp:
        key = Path(tmp) / "identity"
        key.write_text(openssh_private(bytes.fromhex(seed_hex), public))
        key.chmod(0o600)
        derived = subprocess.run(["ssh-keygen", "-y", "-P", "", "-f", key], capture_output=True, check=True)
        assert " ".join(derived.stdout.decode().split()[:2]) == public
        signers = Path(tmp) / "signers"
        signers.write_text("peer " + public + "\n")
        messages = [b"", b"hello", bytes(range(256)) * 40, "∀ P, P → P".encode(), os.urandom(100000)]
        for namespace in ["pudding-cups.groups.v1.event", "x", "a" * 200]:
            for message in messages:
                theirs = subprocess.run(["ssh-keygen", "-Y", "sign", "-n", namespace, "-f", key],
                                        input=message, capture_output=True, check=True).stdout
                ours = lean("sign", namespace, data=seed_hex.encode() + b"\n" + message)
                assert ours == theirs, (namespace, len(message))
                sig = Path(tmp) / "signature"
                sig.write_bytes(ours)
                subprocess.run(["ssh-keygen", "-Y", "verify", "-I", "peer", "-f", signers, "-s", sig,
                                "-n", namespace], input=message, capture_output=True, check=True)
                lean_verify(namespace, public, theirs, message)
                lean_verify(namespace + "x", public, theirs, message, ok=False)
                lean_verify(namespace, public, theirs, message + b"!", ok=False)
                lean_verify(namespace, other, theirs, message, ok=False)
                # A signature has one accepted form.
                lean_verify(namespace, public, theirs + b"\n", message, ok=False)
                lean_verify(namespace, public, theirs.replace(b"\n", b"\r\n"), message, ok=False)
                lean_verify(namespace, public, theirs.replace(b"\n", b"", 2).replace(b"-----", b"-----\n", 1),
                            message, ok=False)
        lean_verify("x", public + " comment", lean("sign", "x", data=seed_hex.encode() + b"\n"), b"", ok=False)
    print("Lean and OpenSSH write the same keys and signatures, and each accepts the other's.")


def test_pack():
    values = [None, True, False, 0, -1, 2**80, -(2**70), "", "plain", "quote\" back\\ slash/",
              "\n\r\t\b\f\x00\x1f\x7f", "é ∀ → 😀 ퟿  ￿", [], {}, [1, [2, [3, {}]]],
              {"b": 1, "a": 2, "": 3, "A": 4, "é": 5, "aa": 6, "😀": 7, "￿": 8},
              {"key": "ssh-ed25519 AAAA", "nested": {"z": [None, "∴"], "y": {"x": -5}}}]
    for value in values:
        ours = lean("pack", data=json.dumps(value).encode())
        theirs = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
        assert ours == theirs, (value, ours, theirs)
        # Lean reads what Python writes without escapes, too.
        assert lean("pack", data=json.dumps(value, ensure_ascii=False).encode()) == theirs
    # Only whole numbers are signed. Python writes them without an exponent, which is the form compared here.
    lean("pack", data=b"1.5", ok=False)
    print("Lean and Python write the same signed form of JSON.")


if __name__ == "__main__":
    test_signatures()
    test_pack()
