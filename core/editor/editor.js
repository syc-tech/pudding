// The Pudding outline editor. Each row is Markdown. `[[name]]` puts the child row with that name in its
// place, `$…$` is LaTeX, and fenced `penrose` blocks are diagrams. Several people can edit at once: each
// row's text is merged character by character, the same way the server merges it.
"use strict";

const { Text, between, compareRanks } = window.PuddingText;
const notebook = document.body.dataset.notebook;
// The server, if this page is served from somewhere else. Pages on other origins cannot use the sign-in
// cookie, so they keep a bearer token from `POST /api/auth/token` in sessionStorage instead.
const server = document.body.dataset.api || "";
const api = `${server}/api/editor/${encodeURIComponent(notebook)}`;
let token = null;
try { token = sessionStorage.getItem("puddingToken"); } catch (_) { /* no storage */ }
const auth = () => token ? { headers: { Authorization: "Bearer " + token } } : { credentials: "same-origin" };
const withAuth = (init = {}) => {
  const a = auth();
  return { ...init, ...(a.credentials ? { credentials: a.credentials } : {}), headers: { ...(init.headers || {}), ...(a.headers || {}) } };
};

// A sign-in lasts ten minutes, so renew it while the page is open.
setInterval(async () => {
  const r = await fetch(server + "/api/auth/refresh", withAuth({ method: "POST" }));
  if (r.ok && token) {
    token = (await r.json()).access_token;
    try { sessionStorage.setItem("puddingToken", token); } catch (_) { /* no storage */ }
  }
}, 5 * 60 * 1000);
const outline = document.getElementById("outline");
const statusLine = document.getElementById("status");

let EventMessage, SubmitMessage, ComposedMessage;
let site = 0;
let seq = 0;
let rows = new Map();      // id -> { place, text: Text, blocks, element }
let schema = null;         // the structure of blocks, from the server
let pending = [];
let flushTimer = null;
let focused = null;        // id of the row being edited
let editingArea = null;    // its text box

const say = (text, problem = false) => {
  statusLine.textContent = text;
  statusLine.classList.toggle("problem", problem);
};

// ---- Values: database values as the protocol sends them -------------------------------------------

const ctorOf = v => v && v.ctor ? v.ctor : null;
const arg = (v, name) => {
  const c = ctorOf(v);
  const a = c && (c.args || []).find(x => x.name === name);
  return a ? a.value : undefined;
};
const str = v => (v && typeof v.str === "string") ? v.str : "";
const items = v => (v && v.seq && v.seq.items) || [];
const bool = v => ctorOf(v) && ctorOf(v).name === "Bool.true";
const opt = v => (ctorOf(v) && ctorOf(v).name === "Option.some") ? arg(v, "val") : null;

// ---- Rendering: one renderer per constructor ------------------------------------------------------

const safeUrl = url => {
  const scheme = /^([a-z][a-z0-9+.-]*):/i.exec(url.replace(/[\u0000- ]/g, ""));
  return !scheme || ["http", "https", "mailto", "tel"].includes(scheme[1].toLowerCase());
};

function el(tag, attrs = {}, ...children) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === "class") e.className = v; else if (k.startsWith("on")) e.addEventListener(k.slice(2), v); else e.setAttribute(k, v);
  }
  for (const c of children.flat()) if (c !== null && c !== undefined) e.append(c);
  return e;
}

// What the rows above define: LaTeX macros, and the Penrose domain and style.
function definitions(id) {
  const chain = [];
  for (let r = rows.get(id); r; r = rows.get(r.place.parent)) chain.unshift(r);
  const env = { macros: "", domain: "", style: "" };
  for (const r of chain) for (const b of r.blocks || []) {
    if (ctorOf(b) && ctorOf(b).name === "Pudding.Block.define") {
      const d = arg(b, "definition");
      const name = ctorOf(d).name;
      if (name === "Pudding.Def.macros") env.macros += str(arg(d, "tex")) + "\n";
      if (name === "Pudding.Def.domain") env.domain = str(arg(d, "penrose"));
      if (name === "Pudding.Def.style") env.style = str(arg(d, "penrose"));
    }
  }
  return env;
}

function renderMath(tex, display, env) {
  const span = el("span", { class: display ? "math display" : "math" });
  if (window.katex) {
    try { window.katex.render(env.macros + tex, span, { displayMode: display, throwOnError: false }); return span; }
    catch (_) { /* shown as source below */ }
  }
  span.textContent = tex;
  return span;
}

const inlineRenderers = {
  "Pudding.Inline.text": v => str(arg(v, "value")),
  "Pudding.Inline.entity": v => str(arg(v, "value")),
  "Pudding.Inline.softBreak": () => " ",
  "Pudding.Inline.hardBreak": () => el("br"),
  "Pudding.Inline.code": v => el("code", {}, str(arg(v, "value"))),
  "Pudding.Inline.emphasis": (v, env) => el("em", {}, inlines(items(arg(v, "children")), env)),
  "Pudding.Inline.strong": (v, env) => el("strong", {}, inlines(items(arg(v, "children")), env)),
  "Pudding.Inline.strike": (v, env) => el("del", {}, inlines(items(arg(v, "children")), env)),
  "Pudding.Inline.link": (v, env) => {
    const url = str(arg(v, "url"));
    const body = inlines(items(arg(v, "children")), env);
    return safeUrl(url) ? el("a", { href: url, target: "_blank", rel: "noopener" }, body) : el("span", {}, body);
  },
  "Pudding.Inline.image": v => {
    const url = str(arg(v, "url"));
    return safeUrl(url) ? el("img", { src: url, alt: "" }) : el("span", {}, "[image]");
  },
  "Pudding.Inline.math": (v, env) => renderMath(str(arg(v, "tex")), bool(arg(v, "display")), env),
  "Pudding.Inline.hole": v => el("span", { class: "hole" }, str(arg(v, "name"))),
};

const blockRenderers = {
  "Pudding.Block.paragraph": (v, env) => el("p", {}, inlines(items(arg(v, "body")), env)),
  "Pudding.Block.heading": (v, env) => {
    const level = Math.min(6, Math.max(1, Number(str(arg(v, "level")) || (arg(v, "level") || {}).int || 1)));
    return el("h" + level, {}, inlines(items(arg(v, "body")), env));
  },
  "Pudding.Block.code": v => el("pre", {}, el("code", {}, str(arg(v, "value")))),
  "Pudding.Block.rule": () => el("hr"),
  "Pudding.Block.quote": (v, env) => el("blockquote", {}, blocks(items(arg(v, "blocks")), env)),
  "Pudding.Block.list": (v, env) => {
    const ordered = opt(arg(v, "start")) !== null;
    return el(ordered ? "ol" : "ul", {}, items(arg(v, "items")).map(item => {
      const checked = opt(arg(item, "checked"));
      const box = checked === null ? null : el("input", { type: "checkbox", disabled: "" });
      if (box && bool(checked)) box.checked = true;
      return el("li", {}, box, blocks(items(arg(item, "blocks")), env));
    }));
  },
  "Pudding.Block.table": (v, env) => el("table", {},
    el("thead", {}, el("tr", {}, items(arg(v, "header")).map(c => el("th", {}, inlines(items(c), env))))),
    el("tbody", {}, items(arg(v, "rows")).map(r => el("tr", {}, items(r).map(c => el("td", {}, inlines(items(c), env))))))),
  "Pudding.Block.diagram": (v, env) => diagram(str(arg(v, "substance")), str(arg(v, "variation")), env),
  "Pudding.Block.define": v => el("div", { class: "define" }, "defines " + ctorOf(arg(v, "definition")).name.split(".").pop()),
  "Pudding.Block.hole": v => el("div", { class: "hole block" }, str(arg(v, "name"))),
  "Pudding.Block.raw": v => el("pre", { class: "raw" }, str(arg(v, "source"))),
};

// A constructor with no renderer of its own is shown with its fields, so new kinds of content still appear.
function generic(v, env) {
  const c = ctorOf(v);
  if (!c) return el("span", {}, v && v.str !== undefined ? v.str : v && v.int !== undefined ? v.int : "");
  return el("span", { class: "generic" }, c.name.split(".").pop(),
    (c.args || []).map(a => el("span", { class: "field" }, a.name + ": ", generic(a.value, env))));
}

function inlines(xs, env) { return xs.map(x => (inlineRenderers[ctorOf(x) && ctorOf(x).name] || generic)(x, env)); }
function blocks(xs, env) { return xs.map(x => (blockRenderers[ctorOf(x) && ctorOf(x).name] || generic)(x, env)); }

let penrose = null;
function diagram(substance, variation, env) {
  const figure = el("figure", { class: "diagram" }, el("pre", {}, substance));
  if (!env.domain || !env.style) return figure;
  (async () => {
    try {
      penrose = penrose || await import(server + "/_pudding/penrose.js?v=" + document.body.dataset.version);
      // Penrose draws into the element it is given.
      const drawing = document.createElement("div");
      await penrose.diagram({ substance, style: env.style, domain: env.domain, variation: variation || "pudding" },
        drawing, async () => undefined);
      figure.replaceChildren(drawing);
    } catch (e) { figure.title = "The diagram could not be drawn: " + e; }
  })();
  return figure;
}

// ---- The outline -----------------------------------------------------------------------------------

function childrenOf(parent) {
  return [...rows.entries()].filter(([, r]) => r.place.parent === parent)
    .sort(([a, x], [b, y]) => compareRanks(x.place.rank, y.place.rank) || (a < b ? -1 : 1));
}

/** Draw the outline again, and keep editing the same row with the cursor where it was. */
function redraw() {
  const keep = focused;
  const caret = editingArea ? editingArea.selectionStart : null;
  focused = null;
  editingArea = null;
  render();
  if (keep && rows.has(keep)) edit(keep, caret);
}

function render() {
  outline.replaceChildren(...childrenOf("").map(([id]) => rowElement(id)));
  if (rows.size === 0) outline.append(el("button", { onclick: () => addRow("", null) }, "Start writing"));
}

function rowElement(id) {
  const r = rows.get(id);
  const kids = el("div", { class: "children" }, childrenOf(id).map(([k]) => rowElement(k)));
  const name = r.place.name ? el("span", { class: "name", title: "This row's name, for [[" + r.place.name + "]]" }, r.place.name) : null;
  const body = el("div", { class: "body", tabindex: "0", onclick: () => edit(id), onfocus: () => edit(id) });
  const bullet = el("button", { class: "bullet", type: "button", title: "Name this row, so [[name]] can use it",
    onclick: () => nameRow(id) }, "•");
  const row = el("div", { class: "row", "data-id": id }, el("div", { class: "line" }, bullet, name, body), kids);
  r.element = row;
  showRow(id);
  return row;
}

function showRow(id) {
  const r = rows.get(id);
  if (!r || !r.element || focused === id) return;
  const body = r.element.querySelector(":scope > .line > .body");
  const content = r.text.toString();
  body.replaceChildren(...(content.trim() ? blocks(r.blocks || [], definitions(id)) : [el("span", { class: "empty" }, "Empty")]));
}

function edit(id, caret = null) {
  if (focused === id) return;
  if (focused) stopEditing();
  const r = rows.get(id);
  focused = id;
  const area = el("textarea", { class: "editing", rows: "1", spellcheck: "true" });
  editingArea = area;
  area.value = r.text.toString();
  const body = r.element.querySelector(":scope > .line > .body");
  body.replaceChildren(area);
  const fit = () => { area.style.height = "auto"; area.style.height = area.scrollHeight + "px"; };
  area.addEventListener("input", () => {
    const edits = r.text.diff(site, area.value);
    if (edits.length) change({ text: { row: id, edits } });
    fit();
    menu(area, id);
  });
  area.addEventListener("keydown", e => keys(e, id, area));
  // Only this text box stops editing: by the time this runs, a redraw may have replaced it.
  area.addEventListener("blur", () => setTimeout(() => {
    if (editingArea === area && document.activeElement !== area) stopEditing();
  }, 0));
  area.addEventListener("select", () => presence(id, area.selectionStart));
  fit();
  area.focus();
  const at = caret === null ? area.value.length : Math.min(caret, area.value.length);
  area.setSelectionRange(at, at);
  presence(id, area.selectionStart);
}

function stopEditing() {
  const id = focused;
  focused = null;
  editingArea = null;
  closeMenu();
  if (id && rows.has(id)) showRow(id);
}

// Name a row, so that `[[name]]` in its parent's text puts it there.
function nameRow(id) {
  const r = rows.get(id);
  const line = r.element.querySelector(":scope > .line");
  const input = el("input", { class: "naming", placeholder: "name", value: r.place.name || "", size: "12" });
  const old = line.querySelector(":scope > .name");
  if (old) old.remove();
  line.querySelector(":scope > .bullet").after(input);
  const done = save => {
    if (!input.isConnected) return;
    const name = input.value.trim();
    input.remove();
    if (save && name !== (r.place.name || "") && (name === "" || /^[A-Za-z0-9_-]+$/.test(name))) {
      r.place = { ...r.place, name: name || null };
      change({ move: r.place });
    }
    redraw();
  };
  input.addEventListener("keydown", e => {
    if (e.key === "Enter") { e.preventDefault(); done(true); }
    if (e.key === "Escape") done(false);
  });
  input.addEventListener("blur", () => done(true));
  input.focus();
  input.select();
}

function siblings(id) { return childrenOf(rows.get(id).place.parent).map(([k]) => k); }

function addRow(parent, after) {
  const list = childrenOf(parent).map(([k, r]) => [k, r.place.rank]);
  const at = after === null ? -1 : list.findIndex(([k]) => k === after);
  const lo = at >= 0 ? list[at][1] : [];
  const hi = at + 1 < list.length ? list[at + 1][1] : null;
  const id = crypto.randomUUID().replaceAll("-", "").slice(0, 12);
  const place = { id, parent, rank: between(lo, hi) };
  rows.set(id, { place, text: new Text(), blocks: [] });
  change({ add: place });
  render();
  edit(id);
}

function move(id, parent, rank) {
  const r = rows.get(id);
  r.place = { ...r.place, parent, rank };
  change({ move: r.place });
  redraw();
}

function keys(e, id, area) {
  const r = rows.get(id);
  const sib = siblings(id);
  const i = sib.indexOf(id);
  if (e.key === "Enter" && !e.shiftKey && area.selectionStart === area.value.length) {
    e.preventDefault();
    addRow(r.place.parent, id);
  } else if (e.key === "Tab" && !e.shiftKey && i > 0) {
    // Indent: the row goes last under the row above it.
    e.preventDefault();
    const under = sib[i - 1];
    const last = childrenOf(under).pop();
    move(id, under, between(last ? last[1].place.rank : [], null));
  } else if (e.key === "Tab" && e.shiftKey && r.place.parent) {
    // Outdent: the row goes right after its parent.
    e.preventDefault();
    const parent = rows.get(r.place.parent);
    const uncles = childrenOf(parent.place.parent);
    const at = uncles.findIndex(([k]) => k === r.place.parent);
    const next = uncles[at + 1];
    move(id, parent.place.parent, between(parent.place.rank, next ? next[1].place.rank : null));
  } else if (e.key === "Backspace" && area.value === "" && childrenOf(id).length === 0) {
    e.preventDefault();
    const before = i > 0 ? sib[i - 1] : r.place.parent;
    rows.delete(id);
    focused = null;
    change({ remove: id });
    render();
    if (before) edit(before);
  } else if (e.key === "Escape") {
    area.blur();
  }
}

// ---- Choosing a kind of block from the type ---------------------------------------------------------

// Markdown that starts each kind of block. The kinds come from the schema the server sends, so a new
// constructor appears in the menu as soon as the server's type has it.
const starters = {
  paragraph: "", heading: "# ", code: "```\n\n```", rule: "---", quote: "> ", list: "- ",
  table: "| a | b |\n| - | - |\n|  |  |", diagram: "```penrose\n\n```", define: "```latex-macros\n\n```",
  hole: "[[name]]", raw: "",
};

function blockKinds() {
  if (!schema) return [];
  const shapes = schema.shapes || [];
  const first = shapes[0] && shapes[0].seq !== undefined ? shapes[shapes[0].seq] : shapes[0];
  return ((first && first.sum && first.sum.ctors) || []).map(c => c.name.split(".").pop());
}

let menuElement = null;
function closeMenu() { if (menuElement) menuElement.remove(); menuElement = null; }

function menu(area, id) {
  closeMenu();
  if (area.value !== "/") return;
  const choices = blockKinds().filter(k => k in starters && k !== "raw");
  menuElement = el("div", { class: "menu" }, choices.map(k => el("button", {
    onmousedown: e => {
      e.preventDefault();
      area.value = starters[k];
      area.dispatchEvent(new Event("input"));
      closeMenu();
      area.focus();
    }
  }, k)));
  area.after(menuElement);
}

// ---- Talking to the server -------------------------------------------------------------------------

function change(c) {
  pending.push(c);
  if (!flushTimer) flushTimer = setTimeout(flush, 60);
}

let presenceNow = null;
function presence(row, cursor) {
  presenceNow = { site, row, cursor: cursor || 0 };
  if (!flushTimer) flushTimer = setTimeout(flush, 60);
}

async function flush() {
  flushTimer = null;
  if (!pending.length && !presenceNow) return;
  seq += 1;
  const message = SubmitMessage.create({ site, seq, changes: pending, presence: presenceNow });
  pending = [];
  presenceNow = null;
  const response = await fetch(api + "/submit", withAuth({
    method: "POST", headers: { "Content-Type": "application/x-protobuf" }, body: SubmitMessage.encode(message).finish(),
  }));
  if (!response.ok) say("Not saved: " + await response.text(), true);
}

const others = new Map(); // site -> row
function apply(event) {
  if (event.welcome) {
    site = Number(event.welcome.site);
    schema = event.welcome.blocks;
    rows = new Map();
    for (const s of event.welcome.rows) {
      const text = new Text();
      text.apply(s.text);
      rows.set(s.place.id, { place: normalize(s.place), text, blocks: s.blocks });
    }
    focused = null;
    render();
    say("Up to date");
  } else if (event.applied) {
    if (Number(event.applied.site) === site) return;
    let structure = false;
    for (const c of event.applied.changes) {
      if (c.add) { rows.set(c.add.id, { place: normalize(c.add), text: new Text(), blocks: [] }); structure = true; }
      if (c.move) { const r = rows.get(c.move.id); if (r) { r.place = normalize(c.move); structure = true; } }
      if (c.remove) { removeBelow(c.remove); structure = true; }
      if (c.text) {
        const r = rows.get(c.text.row);
        if (!r) continue;
        if (focused === c.text.row) {
          // Keep the cursor next to the same character.
          const area = r.element.querySelector("textarea");
          const anchor = r.text.anchor(area.selectionStart);
          r.text.apply(c.text.edits);
          area.value = r.text.toString();
          const at = r.text.position(anchor);
          if (at !== null) area.setSelectionRange(at, at);
        } else r.text.apply(c.text.edits);
      }
    }
    if (structure) redraw();
  } else if (event.rendered) {
    const r = rows.get(event.rendered.row);
    if (r) { r.blocks = event.rendered.blocks; showRow(event.rendered.row); }
    // Rows below may use this row's definitions.
    for (const [id] of rows) if (id !== event.rendered.row && id !== focused) showRow(id);
  } else if (event.saved) {
    say("Saved");
  } else if (event.problem) {
    say(event.problem.reason, true);
    reconnect();
  } else if (event.presence) {
    const p = event.presence;
    if (Number(p.site) === site) return;
    others.set(Number(p.site), p.row);
    for (const r of rows.values()) if (r.element) r.element.querySelector(":scope > .line").classList.remove("others");
    for (const row of others.values()) { const r = rows.get(row); if (r && r.element) r.element.querySelector(":scope > .line").classList.add("others"); }
  }
}

function normalize(place) {
  return { id: place.id, parent: place.parent || "", rank: (place.rank || []).map(Number), name: place.name || null };
}

function removeBelow(id) {
  for (const [k] of childrenOf(id)) removeBelow(k);
  rows.delete(id);
}

let stream = null;
async function connect() {
  say("Connecting…");
  const response = await fetch(api + "/events", withAuth());
  if (response.status === 401) {
    say("Sign in to edit.", true);
    location.href = server + "/account?next=" + encodeURIComponent(location.pathname);
    return;
  }
  if (!response.ok) { say("Could not open this notebook.", true); return; }
  stream = response.body.getReader();
  let buffer = new Uint8Array(0);
  for (;;) {
    const { value, done } = await stream.read();
    if (done) break;
    const joined = new Uint8Array(buffer.length + value.length);
    joined.set(buffer); joined.set(value, buffer.length);
    buffer = joined;
    // Each message follows its length, as a varint.
    for (;;) {
      let length = 0, shift = 0, i = 0;
      while (i < buffer.length && buffer[i] & 0x80) { length |= (buffer[i] & 0x7f) << shift; shift += 7; i++; }
      if (i >= buffer.length) break;
      length |= buffer[i] << shift; i++;
      if (buffer.length < i + length) break;
      const bytes = buffer.slice(i, i + length);
      buffer = buffer.slice(i + length);
      if (length > 0) apply(EventMessage.toObject(EventMessage.decode(bytes), { longs: Number, defaults: false, arrays: true }));
    }
  }
  say("Reconnecting…", true);
  setTimeout(connect, 1000);
}

function reconnect() { if (stream) stream.cancel(); }

document.getElementById("compose").addEventListener("click", async () => {
  const first = childrenOf("")[0];
  if (!first) return;
  const response = await fetch(api + "/compose?row=" + encodeURIComponent(first[0]), withAuth());
  const composed = ComposedMessage.toObject(ComposedMessage.decode(new Uint8Array(await response.arrayBuffer())), { arrays: true });
  const preview = document.getElementById("preview");
  preview.replaceChildren(...blocks(composed.blocks, definitions(first[0])));
  preview.hidden = false;
});

document.getElementById("publish").addEventListener("click", async () => {
  await flush();
  const response = await fetch(api + "/publish", withAuth({ method: "POST" }));
  if (!response.ok) { say("Not published: " + await response.text(), true); return; }
  const { pages } = await response.json();
  say(`Published ${pages.length} page${pages.length === 1 ? "" : "s"}: ` + pages.map(p => "/" + p).join(", "));
});

(async () => {
  const proto = await (await fetch(server + "/_pudding/editor.proto")).text();
  const root = protobuf.parse(proto).root;
  EventMessage = root.lookupType("pudding.editor.Event");
  SubmitMessage = root.lookupType("pudding.editor.Submit");
  ComposedMessage = root.lookupType("pudding.editor.Composed");
  connect();
})();
