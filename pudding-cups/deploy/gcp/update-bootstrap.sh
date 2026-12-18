#!/bin/bash
# Root supervises promotion. Repository code runs only as the builder or service user.
set -euo pipefail
umask 077
state=/var/lib/pudding-cups-deployment
binary=/usr/local/bin/pudding-cups
export PUDDING_CUPS_REMOTE=ssh://git@ssh.github.com:443/syc-tech/pudding.git
export GIT_SSH_COMMAND='ssh -i /var/lib/pudding-cups-builder/deploy-key -o BatchMode=yes -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes -o UserKnownHostsFile=/etc/pudding-cups-deploy/known_hosts -o ConnectTimeout=15'
exec 9>"$state/lock"
flock -n 9 || exit 0
as_builder() { runuser -u pudding-cups-builder -- env HOME=/var/lib/pudding-cups-builder "$@"; }
main_revision() { as_builder git ls-remote --exit-code "$PUDDING_CUPS_REMOTE" refs/heads/main | cut -f1; }
revision=$(main_revision)
[[ $revision =~ ^[a-f0-9]{40}$ ]]
if [[ ! -e $state/activating && -f $state/revision && $(cat "$state/revision") == "$revision" ]]; then exit 0; fi
echo "Building bootstrap revision $revision"
stage=$(mktemp /usr/local/bin/.pudding-cups-deploy.XXXXXX)
trap 'rm -f -- "$stage"' EXIT
as_builder /usr/local/libexec/pudding-cups-build-bootstrap "$revision" >"$stage"
test -s "$stage"
if [[ $(main_revision) != "$revision" ]]; then
    echo "A newer main revision arrived during testing; skipping $revision"
    exit 0
fi
chmod 0755 "$stage"
# Keep a known-good binary across a crash or interruption during activation.
if [[ ! -e $state/activating ]]; then
    cp -p "$binary" "$state/previous.tmp"
    mv -f "$state/previous.tmp" "$state/previous"
    touch "$state/activating"
fi
mv -f "$stage" "$binary"
healthy() {
    systemctl is-active --quiet pudding-cups &&
    curl -fsS --max-time 3 http://127.0.0.1:7331/inventory |
        python3 -c 'import hashlib,json,sys
key=json.load(sys.stdin)["inventory"]["key"].encode()
sys.exit(hashlib.sha256(key).hexdigest()!=open("/etc/pudding-cups-deploy/identity").read().strip())'
}
if systemctl restart pudding-cups; then
    for attempt in {1..20}; do
        if healthy; then
            echo "$revision" > "$state/revision.tmp"
            mv -f "$state/revision.tmp" "$state/revision"
            rm -f "$state/activating"
            echo "Serving bootstrap revision $revision"
            exit 0
        fi
        sleep 1
    done
fi
echo "Health check failed for $revision; restoring previous binary" >&2
install -m 0755 "$state/previous" "$stage"
mv -f "$stage" "$binary"
# A crashing candidate can exhaust systemd's start limit before the probe times out.
systemctl reset-failed pudding-cups
systemctl restart pudding-cups
rm -f "$state/activating"
exit 1
