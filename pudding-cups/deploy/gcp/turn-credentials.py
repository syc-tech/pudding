#!/usr/bin/env python3
"""Issue a one-hour coturn credential on the bootstrap VM."""
import base64
import hmac
import json
import secrets
import time
from pathlib import Path
from urllib.request import Request, urlopen

metadata = Request(
    "http://metadata.google.internal/computeMetadata/v1/instance/network-interfaces/0/access-configs/0/external-ip",
    headers={"Metadata-Flavor": "Google"},
)
with urlopen(metadata, timeout=5) as response:
    host = response.read().decode().strip()
username = f"{int(time.time()) + 3600}:{secrets.token_hex(8)}"
secret = Path("/etc/pudding-cups-turn-secret").read_bytes().strip()
credential = base64.b64encode(hmac.digest(secret, username.encode(), "sha1")).decode()
print(json.dumps({"urls": [f"turn:{host}:3478?transport={t}" for t in ("udp", "tcp")],
                  "username": username, "credential": credential}))
