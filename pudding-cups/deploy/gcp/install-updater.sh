#!/bin/bash
# Run on the VM as root with the verified GitHub ED25519 host key and node fingerprint.
set -euo pipefail
source_dir=$(dirname "$(realpath "$0")")
host_key=${1:?path to pinned known_hosts}
identity=${2:?expected public Pudding Cups identity}
[[ $identity =~ ^[0-9a-f]{64}$ ]]
id pudding-cups-builder >/dev/null 2>&1 || useradd --system --create-home --home-dir /var/lib/pudding-cups-builder --shell /usr/sbin/nologin pudding-cups-builder
install -d -m 0700 -o pudding-cups-builder -g pudding-cups-builder /var/lib/pudding-cups-builder
install -d -m 0755 /etc/pudding-cups-deploy /usr/local/libexec
install -d -m 0700 /var/lib/pudding-cups-deployment
install -m 0644 "$host_key" /etc/pudding-cups-deploy/known_hosts
echo "$identity" > /etc/pudding-cups-deploy/identity
if [[ ! -e /var/lib/pudding-cups-builder/deploy-key ]]; then
    runuser -u pudding-cups-builder -- ssh-keygen -q -t ed25519 -N '' -C pudding-cups-bootstrap-readonly -f /var/lib/pudding-cups-builder/deploy-key
fi
install -m 0755 "$source_dir/build-bootstrap.sh" /usr/local/libexec/pudding-cups-build-bootstrap
install -m 0755 "$source_dir/update-bootstrap.sh" /usr/local/libexec/pudding-cups-update-bootstrap
cat >/etc/systemd/system/pudding-cups-deploy.service <<'UNIT'
[Unit]
Description=Test and install the latest Pudding Cups main revision
After=network-online.target
Wants=network-online.target
[Service]
Type=oneshot
ExecStart=/usr/local/libexec/pudding-cups-update-bootstrap
TimeoutStartSec=30min
PrivateTmp=true
Nice=10
UNIT
cat >/etc/systemd/system/pudding-cups-deploy.timer <<'UNIT'
[Unit]
Description=Watch the Pudding Cups main branch for bootstrap deployments
[Timer]
OnBootSec=45s
OnUnitInactiveSec=5min
AccuracySec=5s
[Install]
WantedBy=timers.target
UNIT
systemctl daemon-reload
cat /var/lib/pudding-cups-builder/deploy-key.pub
