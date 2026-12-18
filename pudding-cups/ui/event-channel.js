// Bind an already-open WebSocket or reliable ordered RTCDataChannel to the peer API.
// One request in flight per direction keeps replies ordered without a shared clock.
export function puddingCupsChannel(channel, {serve = false, timeout = 16000} = {}) {
  let pending, serving = false, closed = false;
  function stop() {
    closed = true;
    if (pending) pending.reject(new Error("Event channel closed"));
    pending = undefined;
    channel.removeEventListener("message", message);
    channel.removeEventListener("close", stop);
    channel.removeEventListener("error", stop);
  }
  function abort() {
    stop();
    channel.close();
  }
  async function message({data}) {
    try {
      if (typeof data !== "string" || data.length > 32 * 1024 * 1024) return abort();
      const frame = JSON.parse(data);
      if ("ok" in frame || "error" in frame) {
        if (!pending) return abort();
        const waiter = pending;
        pending = undefined;
        if ("error" in frame) waiter.reject(new Error(String(frame.error)));
        else waiter.resolve(frame.ok);
        return;
      }
      if (!serve || serving || data.length > 6 * 1024 * 1024) return abort();
      serving = true;
      try {
        const response = await fetch("/node/peer-events", {
          method: "POST", credentials: "omit", headers: {"Content-Type":"application/json"}, body: data
        });
        const result = await response.json();
        channel.send(JSON.stringify(response.ok ? {ok: result} : {error: result.error}));
      } finally {
        serving = false;
      }
    } catch {
      abort();
    }
  }
  channel.addEventListener("message", message);
  channel.addEventListener("close", stop);
  channel.addEventListener("error", stop);
  return {
    async request(type, data = {}) {
      if (closed || pending) throw new Error("Event channel unavailable");
      const timer = setTimeout(abort, timeout);
      try {
        return await new Promise((resolve, reject) => {
          pending = {resolve, reject};
          channel.send(JSON.stringify({v:1, type, data}));
        });
      } finally {
        clearTimeout(timer);
        pending = undefined;
      }
    },
    close: abort
  };
}
