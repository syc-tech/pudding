#!/usr/bin/env bash
# Run as root on a Debian Compute Engine VM with the clean Pudding Cups source archive as $1.
set -euo pipefail
archive=$(realpath "${1:?pass the Pudding Cups source zip}")
metadata=http://metadata.google.internal/computeMetadata/v1/instance/network-interfaces/0
internal=$(curl -fsS -H 'Metadata-Flavor: Google' "$metadata/ip")
external=$(curl -fsS -H 'Metadata-Flavor: Google' "$metadata/access-configs/0/external-ip")

export DEBIAN_FRONTEND=noninteractive
apt-get update
apt-get install -y build-essential ca-certificates coturn curl elan git openssh-client openssl python3 unzip zstd
if ! id pudding-cups >/dev/null 2>&1; then
    useradd --system --create-home --home-dir /var/lib/pudding-cups --shell /usr/sbin/nologin pudding-cups
fi
install -d -o pudding-cups -g pudding-cups /var/lib/pudding-cups/src /var/lib/pudding-cups/workspace
install -o pudding-cups -g pudding-cups -m 0600 "$archive" /var/lib/pudding-cups/src/source.zip
runuser -u pudding-cups -- bash -ec '
    cd /var/lib/pudding-cups/src
    unzip -qo source.zip
    cd pudding
    elan toolchain install "$(cat lean-toolchain)"
    lake build pudding-cups
'
install -m 0755 /var/lib/pudding-cups/src/pudding/.lake/build/bin/pudding-cups /usr/local/bin/pudding-cups
install -m 0644 /var/lib/pudding-cups/src/pudding/lean-toolchain /var/lib/pudding-cups/workspace/lean-toolchain

cat >/etc/systemd/system/pudding-cups.service <<UNIT
[Unit]
Description=Pudding Cups bootstrap node
After=network-online.target
Wants=network-online.target
[Service]
User=pudding-cups
WorkingDirectory=/var/lib/pudding-cups/workspace
ExecStart=/usr/local/bin/pudding-cups --bind 0.0.0.0 --port 7331 --advertise http://$external:7331 serve
Restart=on-failure
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
ProtectSystem=strict
ReadWritePaths=/var/lib/pudding-cups/workspace
[Install]
WantedBy=multi-user.target
UNIT

# coturn validates time-limited credentials. Keep the signing secret on the VM.
umask 077
if [[ ! -s /etc/pudding-cups-turn-secret ]]; then
    openssl rand -hex 32 >/etc/pudding-cups-turn-secret
fi
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
cat >"$tmp" <<TURN
listening-ip=$internal
relay-ip=$internal
external-ip=$external/$internal
listening-port=3478
min-port=49160
max-port=49223
realm=pudding-cups-$external
fingerprint
use-auth-secret
static-auth-secret=$(cat /etc/pudding-cups-turn-secret)
stale-nonce=600
user-quota=4
total-quota=32
no-cli
no-tls
no-dtls
no-tcp-relay
no-multicast-peers
denied-peer-ip=0.0.0.0-0.255.255.255
denied-peer-ip=10.0.0.0-10.255.255.255
denied-peer-ip=100.64.0.0-100.127.255.255
denied-peer-ip=127.0.0.0-127.255.255.255
denied-peer-ip=169.254.0.0-169.254.255.255
denied-peer-ip=172.16.0.0-172.31.255.255
denied-peer-ip=192.168.0.0-192.168.255.255
TURN
install -o root -g turnserver -m 0640 "$tmp" /etc/turnserver.conf
systemctl daemon-reload
systemctl enable pudding-cups coturn
systemctl restart pudding-cups coturn
systemctl is-active pudding-cups coturn
