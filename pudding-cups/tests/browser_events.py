"""Exercise the event adapter over a real local RTCDataChannel in Chrome."""
from pathlib import Path
import tempfile

from playwright.sync_api import sync_playwright

from identities import server


def test_browser_events():
    with tempfile.TemporaryDirectory() as temp, server(Path(temp),"default",workspace=True) as url, sync_playwright() as pw:
        with pw.chromium.launch(channel="chrome",args=["--allow-loopback-in-peer-connection","--disable-features=WebRtcHideLocalIpsWithMdns"]) as browser:
            page = browser.new_page()
            page.goto(url)
            status = page.evaluate("""async () => {
              const {puddingCupsChannel} = await import('/event-channel.js');
              const a = new RTCPeerConnection(), b = new RTCPeerConnection();
              function bounded(promise, where) {
                return Promise.race([promise, new Promise((_, reject) =>
                  setTimeout(() => reject(Error(where + ': ' + a.iceConnectionState + '/' + b.iceConnectionState)), 10000))]);
              }
              try {
                const channel = a.createDataChannel('pudding-cups-events');
                const ready = new Promise(resolve => channel.onopen = resolve);
                const peer = new Promise(resolve => b.ondatachannel = e => resolve(e.channel));
                async function describe(from, to, sdp) {
                  const gathered = new Promise(resolve => {
                    from.onicegatheringstatechange = () => {
                      if (from.iceGatheringState === 'complete') resolve();
                    };
                  });
                  await from.setLocalDescription(sdp);
                  await bounded(gathered,'ICE gathering');
                  await to.setRemoteDescription(from.localDescription);
                }
                await describe(a, b, await a.createOffer());
                await describe(b, a, await b.createAnswer());
                puddingCupsChannel(await bounded(peer,"remote data channel"), {serve:true});
                await bounded(ready,"open");
                const client = puddingCupsChannel(channel);
                const result = await client.request('inventory.get');
                try { await client.request('ui.workspace'); }
                catch (err) { return [result.inventory.capabilities, err.message]; }
                throw Error('Peer received workspace privileges');
              } finally { a.close(); b.close(); }
            }""")
            assert "mailbox-v1" in status[0] and "local workspace required" in status[1]
    print("Verified WebRTC data channel inventory read and workspace isolation.")


if __name__ == "__main__":
    test_browser_events()
