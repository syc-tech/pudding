// The editor end to end: a real server, two signed-in browsers editing one notebook at once, saving,
// and the notebook surviving a restart. Usage: node tests/editor_http.mjs PATH/TO/pudding
import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(join(here, "wire", "package.json"));
const protobuf = require("protobufjs");
const { Text, between } = createRequire(import.meta.url)("../core/editor/text.js");
const root = protobuf.loadSync(join(here, "..", "core", "protocol", "editor.proto"));
const Event = root.lookupType("pudding.editor.Event");
const Submit = root.lookupType("pudding.editor.Submit");

const exe = (await import("node:path")).resolve(process.argv[2]);
const site = mkdtempSync(join(tmpdir(), "pudding-editor-"));
const port = 18000 + Math.floor(Math.random() * 1000);
const base = `http://localhost:${port}`;
const fail = message => { console.error(message); cleanup(); process.exit(1); };
const sleep = ms => new Promise(r => setTimeout(r, ms));
let server = null;
function cleanup() { if (server) server.kill(); rmSync(site, { recursive: true, force: true }); }

for (const [login, role] of [["ada", "editor"], ["bo", "editor"], ["cy", "reader"]]) {
  const r = spawnSync(exe, ["user", "add", login, role], { cwd: site, input: "a long enough password\n" });
  if (r.status !== 0) fail(`user add: ${r.stderr}`);
}

async function start() {
  server = spawn(exe, [], { cwd: site, stdio: "ignore",
    env: { ...process.env, PUDDING_PORT: String(port), PUDDING_CORS_ORIGINS: "https://app.example" } });
  for (let i = 0; i < 100; i++) {
    try { await fetch(base + "/_pudding/editor.css"); return; } catch { await sleep(100); }
  }
  fail("the server did not start");
}

async function token(login) {
  const r = await fetch(base + "/api/auth/token", { method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ login, password: "a long enough password" }) });
  if (!r.ok) fail(`sign in: ${r.status}`);
  return (await r.json()).access_token;
}

// A browser: reads the event stream and keeps each row's text.
async function browser(login) {
  const auth = { Authorization: "Bearer " + await token(login) };
  const b = { auth, site: 0, seq: 0, rows: new Map(), events: [] };
  const response = await fetch(base + "/api/editor/ideas/events", { headers: auth });
  if (!response.ok) fail(`events: ${response.status}`);
  const reader = response.body.getReader();
  (async () => {
    let buffer = new Uint8Array(0);
    for (;;) {
      const { value, done } = await reader.read().catch(() => ({ done: true }));
      if (done) return;
      const joined = new Uint8Array(buffer.length + value.length);
      joined.set(buffer); joined.set(value, buffer.length); buffer = joined;
      for (;;) {
        const r = protobuf.Reader.create(buffer);
        let bytes;
        try { bytes = r.bytes(); } catch { break; }
        buffer = buffer.slice(r.pos);
        if (!bytes.length) continue;
        const e = Event.toObject(Event.decode(bytes), { longs: Number, arrays: true });
        b.events.push(e);
        if (e.welcome) {
          b.site = e.welcome.site;
          for (const s of e.welcome.rows) { const t = new Text(); t.apply(s.text); b.rows.set(s.place.id, t); }
        }
        if (e.applied && e.applied.site !== b.site) for (const c of e.applied.changes) {
          if (c.add) b.rows.set(c.add.id, new Text());
          if (c.text) b.rows.get(c.text.row).apply(c.text.edits);
        }
      }
    }
  })();
  b.cancel = () => reader.cancel();
  for (let i = 0; i < 50 && !b.site; i++) await sleep(50);
  if (!b.site) fail("no welcome");
  return b;
}

async function submit(b, changes) {
  b.seq += 1;
  const body = Submit.encode(Submit.create({ site: b.site, seq: b.seq, changes })).finish();
  return fetch(base + "/api/editor/ideas/submit", { method: "POST",
    headers: { ...b.auth, "Content-Type": "application/x-protobuf" }, body });
}

await start();
const ada = await browser("ada");
const bo = await browser("bo");
// Ada adds a row and types; Bo sees it.
ada.rows.set("r1", new Text());
const typed = ada.rows.get("r1").typeAt(ada.site, 0, "Claim: $x^2 \\ge 0$");
let r = await submit(ada, [{ add: { id: "r1", parent: "", rank: between([], null) } }, { text: { row: "r1", edits: typed } }]);
if (r.status !== 204) fail(`submit: ${r.status} ${await r.text()}`);
await sleep(300);
if (bo.rows.get("r1")?.toString() !== "Claim: $x^2 \\ge 0$") fail("Bo does not see Ada's row");
// Both type in the same row at once.
const a1 = ada.rows.get("r1").typeAt(ada.site, 0, "First ");
const b1 = bo.rows.get("r1").typeAt(bo.site, bo.rows.get("r1").toString().length, " for real x");
await Promise.all([submit(ada, [{ text: { row: "r1", edits: a1 } }]), submit(bo, [{ text: { row: "r1", edits: b1 } }])]);
await sleep(400);
const expected = "First Claim: $x^2 \\ge 0$ for real x";
if (ada.rows.get("r1").toString() !== expected || bo.rows.get("r1").toString() !== expected)
  fail(`they differ: ${ada.rows.get("r1")} / ${bo.rows.get("r1")}`);
// The server sends the row's blocks, with the math parsed.
const rendered = bo.events.filter(e => e.rendered && e.rendered.row === "r1").pop();
if (!JSON.stringify(rendered).includes("Pudding.Inline.math")) fail("no math in the rendered row");
// A reader cannot edit, and nobody can use another browser's site.
const cy = await browser("cy");
r = await submit(cy, [{ text: { row: "r1", edits: cy.rows.get("r1").typeAt(cy.site, 0, "x") } }]);
if (r.status !== 403) fail(`a reader edited: ${r.status}`);
r = await submit({ ...bo, site: ada.site }, [{ text: { row: "r1", edits: [] } }]);
if (r.status !== 403) fail(`a browser used another's site: ${r.status}`);
// Saved after a pause.
await sleep(1800);
if (!ada.events.some(e => e.saved)) fail("not saved");
ada.cancel(); bo.cancel(); cy.cancel();
// After a restart, the notebook is the same.
server.kill();
await sleep(500);
await start();
const later = await browser("bo");
if (later.rows.get("r1")?.toString() !== expected) fail(`after a restart: ${later.rows.get("r1")}`);
// The server serves the editor's current files, not ones from an older build.
const served = await (await fetch(base + "/_pudding/editor.js")).text();
if (served !== (await import("node:fs")).readFileSync(join(here, "..", "core", "editor", "editor.js"), "utf8")) fail("editor.js is out of date in the build");
const page = await (await fetch(base + "/editor/ideas", { headers: later.auth })).text();
if (!page.includes('data-notebook="ideas"')) fail("the editor page");
// Sharing publicly needs everyone who edited: Ada proposes, and nothing is public until Bo agrees.
const shareAs = (who, action, details = {}) => fetch(base + "/api/editor/ideas/share", { method: "POST",
  headers: { ...who.auth, "Content-Type": "application/json" }, body: JSON.stringify({ action, ...details }) });
r = await shareAs(ada, "propose", { space: "bo", page: "first" });
if (r.status !== 409) fail("Ada published into Bo's namespace");
r = await shareAs(ada, "propose", { space: "ada", page: "first" });
if (r.status !== 204) fail(`propose: ${r.status} ${await r.text()}`);
if ((await fetch(base + "/ada/first")).ok) fail("shared before everyone agreed");
r = await shareAs(later, "approve");
if (r.status !== 204) fail(`approve: ${r.status} ${await r.text()}`);
await sleep(200);
const shared = later.events.filter(e => e.sharing).pop();
if (!shared || JSON.stringify(shared.sharing.pages) !== '["ada/first"]') fail(`sharing news: ${JSON.stringify(shared)}`);
const published = await (await fetch(base + "/ada/first")).text();
if (!(await (await fetch(base + "/ada")).text()).includes('href="/ada/first"')) fail("the namespace lists its pages");
if (!published.includes('class="math"') || !published.includes("/_pudding/page.js")) fail("published page");
// Nothing comes from another site: KaTeX, its fonts and Penrose are served from here.
for (const html of [page, published]) if (/https?:\/\//.test(html.replace(/<a [^>]*>/g, ""))) fail("a page loads something from another site");
const css = await (await fetch(base + "/_pudding/katex.min.css")).text();
const font = css.match(/\/_pudding\/fonts\/([A-Za-z0-9_-]+\.woff2)/)[1];
r = await fetch(base + "/_pudding/fonts/" + font);
const want = (await import("node:fs")).readFileSync(join(here, "..", "core", "editor", "vendor", "fonts", font));
if (r.headers.get("content-type") !== "font/woff2" || Buffer.compare(Buffer.from(await r.arrayBuffer()), want) !== 0) fail("font");
for (const f of ["katex.min.js", "penrose.js", "page.js"]) if (!(await fetch(base + "/_pudding/" + f)).ok) fail(f);
// Anyone who edited the notebook can take its page down again, without asking the others.
if (JSON.stringify(shared.sharing.published) !== '["ada/first"]') fail(`the notebook's pages: ${JSON.stringify(shared.sharing)}`);
r = await shareAs(later, "unpublish", { page: "ada/first" });
if (r.status !== 204) fail(`unpublish: ${r.status} ${await r.text()}`);
if ((await fetch(base + "/ada/first")).status !== 404) fail("still public after it was taken down");
await sleep(200);
if ((later.events.filter(e => e.sharing).pop().sharing.published || []).length) fail("the notebook still lists the page");
// A token can be exchanged for a new one; the old one then stops working.
r = await fetch(base + "/api/auth/refresh", { method: "POST", headers: later.auth });
if (!r.ok) fail(`refresh: ${r.status}`);
const fresh = { Authorization: "Bearer " + (await r.json()).access_token };
if ((await fetch(base + "/api/auth/me", { headers: fresh })).status !== 200) fail("the new token");
if ((await fetch(base + "/api/auth/me", { headers: later.auth })).status !== 401) fail("the old token still works");
// Pages on an allowed origin may call the API with a bearer token; others may not.
r = await fetch(base + "/api/auth/me", { method: "OPTIONS", headers: { Origin: "https://app.example",
  "Access-Control-Request-Method": "GET", "Access-Control-Request-Headers": "authorization" } });
if (r.status !== 204 || r.headers.get("access-control-allow-origin") !== "https://app.example") fail("preflight");
r = await fetch(base + "/api/auth/me", { headers: { ...fresh, Origin: "https://app.example" } });
if (r.headers.get("access-control-allow-origin") !== "https://app.example") fail("cors");
r = await fetch(base + "/api/auth/me", { headers: { ...fresh, Origin: "https://evil.example" } });
if (r.headers.get("access-control-allow-origin")) fail("cors for another origin");
// Only allowed sites are included from, and the reason shows in the notebook.
{
  const writer = await browser("bo");
  writer.rows.set("inc", new Text());
  const edits = writer.rows.get("inc").typeAt(writer.site, 0, "```include\nhttps://example.org/post.md\n```\n");
  r = await submit(writer, [{ add: { id: "inc", parent: "", rank: between([9], null) } }, { text: { row: "inc", edits } }]);
  if (r.status !== 204) fail(`include: ${r.status}`);
  await sleep(500);
  const list = await (await fetch(base + "/api/editor/ideas/sources", { headers: writer.auth })).json();
  const entry = list.find(x => x.url === "https://example.org/post.md");
  if (!entry || !/not a site this server includes from/.test(entry.error || "")) fail(`sources: ${JSON.stringify(list)}`);
  writer.cancel();
}
// A notebook in Ada's namespace is Ada's alone: Bo cannot open it, or even tell it exists.
const adaAuth = { Authorization: "Bearer " + await token("ada") };
const boAuth = { Authorization: "Bearer " + await token("bo") };
const mine = new AbortController();
r = await fetch(base + "/api/editor/ada/private/events", { headers: adaAuth, signal: mine.signal });
if (r.status !== 200) fail(`Ada opens her own notebook: ${r.status}`);
mine.abort();
if ((await fetch(base + "/api/editor/ada/private/events", { headers: boAuth })).status !== 404) fail("Bo opened Ada's notebook");
if ((await fetch(base + "/editor/ada/private", { headers: boAuth })).status !== 404) fail("Bo saw Ada's notebook page");
if (!(await (await fetch(base + "/editor/ada/private", { headers: adaAuth })).text()).includes('data-notebook="ada/private"')) fail("Ada's notebook page");
await sleep(1500);
if ((await (await fetch(base + "/editor", { headers: boAuth })).text()).includes("ada/private")) fail("Bo's list shows Ada's notebook");
later.cancel();
cleanup();
console.log("editor over HTTP: two browsers converged, edits saved, a restart kept them, access was checked, " +
  "a page was published with local math and taken down, tokens refresh, and CORS allows only the listed origin; a namespaced notebook is private, includes only from allowed sites");
process.exit(0);
