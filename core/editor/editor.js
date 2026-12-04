// The Pudding outline editor. Each row is Markdown. `[[name]]` puts the child row with that name in its
// place, `$…$` is LaTeX, and fenced `penrose` blocks are diagrams. Several people can edit at once: each
// row's text is merged character by character, the same way the server merges it.
"use strict";

const { Text, between, compareRanks, openFence } = window.PuddingText;
const notebook = document.body.dataset.notebook;
// The server, if this page is served from somewhere else. Pages on other origins cannot use the sign-in
// cookie, so they keep a bearer token from `POST /api/auth/token` in sessionStorage instead.
const server = document.body.dataset.api || "";
const api = `${server}/api/editor/${notebook.split("/").map(encodeURIComponent).join("/")}`;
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
  "Pudding.Block.dataset": v => datasetTable(str(arg(v, "name")), items(arg(v, "columns")).map(str),
    items(arg(v, "rows")).map(r => items(r).map(str))),
  "Pudding.Block.include": (v, env) => includeCard(str(arg(v, "url")), env),
  "Pudding.Block.chart": v => chartFigure(str(arg(v, "kind")), str(arg(v, "dataset")), str(arg(v, "x")),
    str(arg(v, "y")), str(arg(v, "title"))),
};

// A dataset folds away to one line: its name, how many rows, and its columns.
function datasetTable(name, columns, data) {
  return el("details", { class: "dataset" },
    el("summary", {}, el("strong", {}, name), ` · ${data.length} row${data.length === 1 ? "" : "s"} · ${columns.join(", ")}`),
    el("div", { class: "scroll" }, el("table", {},
      el("thead", {}, el("tr", {}, columns.map(c => el("th", {}, c)))),
      el("tbody", {}, data.map(r => el("tr", {}, r.map(c => el("td", {}, c))))))));
}

// A file from another site: where it is from, whether the server has a copy, and the copy itself, folded.
function includeCard(url, env) {
  const status = el("span", { class: "status" }, "Fetching…");
  const body = el("div", { class: "included" });
  const refresh = el("button", { type: "button", class: "link", onclick: async e => {
    e.stopPropagation();
    status.textContent = "Fetching…";
    const r = await fetch(api + "/refresh?url=" + encodeURIComponent(url), withAuth({ method: "POST" }));
    if (!r.ok) status.textContent = await r.text();
  } }, "Refresh");
  const card = el("details", { class: "include" },
    // Opening the card shows the copy; it does not start editing the row.
    el("summary", { onclick: e => e.stopPropagation() }, el("strong", {}, "Included "), el("a", { href: url, target: "_blank", rel: "noopener",
      onclick: e => e.stopPropagation() }, url.replace(/^https:\/\//, "")), " · ", status, " ", refresh),
    body);
  card.addEventListener("toggle", async () => {
    if (!card.open || body.childElementCount) return;
    const r = await fetch(api + "/source?url=" + encodeURIComponent(url), withAuth());
    if (!r.ok) return;
    const msg = ComposedMessage.toObject(ComposedMessage.decode(new Uint8Array(await r.arrayBuffer())), { arrays: true });
    body.replaceChildren(...blocks(msg.blocks, env));
  });
  fetch(api + "/sources", withAuth()).then(r => r.ok ? r.json() : []).then(list => {
    const s = list.find(x => x.url === url);
    if (!s) return;
    status.textContent = s.error ? s.error : s.loading ? "Fetching…"
      : `${s.title ? "“" + s.title + "”, " : ""}fetched ${new Date(s.fetched * 1000).toLocaleString()}`;
    status.classList.toggle("problem", !!s.error);
  });
  return card;
}

// Find a dataset by name anywhere in the notebook.
function findDataset(name) {
  const search = bs => {
    for (const b of bs || []) {
      const c = ctorOf(b);
      if (!c) continue;
      if (c.name === "Pudding.Block.dataset" && str(arg(b, "name")) === name)
        return { columns: items(arg(b, "columns")).map(str), rows: items(arg(b, "rows")).map(r => items(r).map(str)) };
      for (const a of c.args || []) { const found = search(items(a.value)); if (found) return found; }
    }
    return null;
  };
  for (const r of rows.values()) { const found = search(r.blocks); if (found) return found; }
  return null;
}

function chartFigure(kind, dataset, x, y, title) {
  const figure = el("figure", { class: "chart" });
  const data = findDataset(dataset);
  const drawn = data ? window.PuddingCharts.draw({ kind, columns: data.columns, rows: data.rows, x, y, title })
    : `There is no dataset named "${dataset}" in this notebook.`;
  if (typeof drawn === "string") figure.append(el("p", { class: "chart-problem" }, drawn));
  else figure.append(drawn);
  figure.append(el("figcaption", {}, title || `${y} by ${x}`));
  return figure;
}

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

// The row the outline is zoomed into, from the address, so Back and Forward work. "" is the whole notebook.
let zoom = "";
function zoomFromAddress() {
  const id = decodeURIComponent(location.hash.replace(/^#\/?/, ""));
  zoom = rows.has(id) ? id : "";
}
window.addEventListener("hashchange", () => { zoomFromAddress(); focused = null; editingArea = null; render(); });

function zoomTo(id) {
  location.hash = id ? "#/" + encodeURIComponent(id) : "";
}

function ancestors(id) {
  const chain = [];
  for (let r = rows.get(id); r; r = rows.get(r.place.parent)) chain.unshift(r.place.id);
  return chain;
}

// A short label for a row, for breadcrumbs: its first line, with math typeset.
function label(id) {
  const line = (rows.get(id).text.toString().split("\n").find(l => l.trim()) || "").replace(/^#+\s*/, "");
  if (!line.trim()) return document.createTextNode("Untitled");
  const out = el("span", { class: "crumb-label" });
  let length = 0;
  // Text and `$…$` math alternate; other Markdown marks are dropped.
  for (const [i, part] of line.split(/(\$[^$]+\$)/).entries()) {
    if (length > 40) { out.append("…"); break; }
    if (i % 2 === 1) { out.append(renderMath(part.slice(1, -1), false, definitions(id))); length += part.length / 2; }
    else {
      const plain = part.replace(/[*_`\[\]]/g, "");
      const room = 40 - length;
      out.append(plain.length > room ? plain.slice(0, room) + "…" : plain);
      length += plain.length;
    }
  }
  return out;
}

// A plain-text label, where text is needed.
function plainLabel(id) {
  const line = (rows.get(id).text.toString().split("\n").find(l => l.trim()) || "Untitled").replace(/^#+\s*/, "");
  return line.replace(/[*_`$\[\]]/g, "").trim().slice(0, 40) || "Untitled";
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
  if (zoom && !rows.has(zoom)) zoom = "";
  // Breadcrumbs: the notebook, then each row above the one zoomed into.
  const crumbs = document.getElementById("crumbs");
  const trail = zoom ? ancestors(zoom) : [];
  crumbs.replaceChildren(
    el("a", { href: "#", onclick: e => { e.preventDefault(); zoomTo(""); } }, notebook),
    ...trail.flatMap((id, i) => [el("span", { class: "sep", "aria-hidden": "true" }, "›"),
      i === trail.length - 1 ? el("span", { "aria-current": "page" }, label(id))
        : el("a", { href: "#/" + encodeURIComponent(id), onclick: e => { e.preventDefault(); zoomTo(id); } }, label(id))]));
  const parts = [];
  if (zoom) {
    // The row zoomed into is the page's title, and its children are the outline.
    const title = rowElement(zoom, false);
    title.classList.add("title");
    parts.push(title);
  }
  parts.push(...childrenOf(zoom).map(([id]) => rowElement(id)));
  if (!childrenOf(zoom).length) parts.push(el("button", { class: "start", onclick: () => addRow(zoom, null) },
    zoom ? "Add a row" : "Start writing"));
  outline.replaceChildren(...parts);
}

function rowElement(id, withChildren = true) {
  const r = rows.get(id);
  const kids = withChildren ? el("div", { class: "children" }, childrenOf(id).map(([k]) => rowElement(k))) : null;
  const name = r.place.name
    ? el("button", { class: "name", type: "button", title: "Its name, for [[" + r.place.name + "]]. Click to change it.",
        onclick: () => nameRow(id) }, r.place.name)
    : el("button", { class: "name unnamed", type: "button", title: "Name this row, so [[name]] can put it in its parent",
        onclick: () => nameRow(id) }, "name");
  const body = el("div", { class: "body", tabindex: "0", onclick: e => { if (!e.target.closest("a")) edit(id); }, onfocus: () => edit(id) });
  const collapsedCount = withChildren ? 0 : childrenOf(id).length;
  const bullet = el("button", { class: "bullet" + (childrenOf(id).length ? " parent" : ""), type: "button", draggable: "true",
    title: "Zoom in (⌥→). Drag to move.", "aria-label": "Zoom into this row", onclick: () => zoomTo(id) }, "•");
  bullet.addEventListener("dragstart", e => dragStart(e, id));
  bullet.addEventListener("dragend", dragEnd);
  const line = el("div", { class: "line" }, bullet, body, name);
  line.addEventListener("dragover", e => dragOver(e, id, line));
  line.addEventListener("dragleave", () => line.classList.remove("drop-before", "drop-after", "drop-inside"));
  line.addEventListener("drop", e => drop(e, id, line));
  const row = el("div", { class: "row", "data-id": id }, line, kids);
  if (collapsedCount) row.dataset.children = collapsedCount;
  r.element = row;
  showRow(id);
  return row;
}

function showRow(id) {
  const r = rows.get(id);
  if (!r || !r.element || focused === id) return;
  const body = r.element.querySelector(":scope > .line > .body");
  const content = r.text.toString();
  body.replaceChildren(...(content.trim() ? blocks(r.blocks || [], definitions(id))
    : [el("span", { class: "empty" }, id === zoom ? "Untitled" : "")]));
}

function edit(id, caret = null) {
  if (focused === id) return;
  if (focused) stopEditing();
  const r = rows.get(id);
  // A row that is not on screen, for example outside the zoomed row, cannot be edited.
  if (!r || !r.element || !r.element.isConnected) return;
  focused = id;
  r.element.querySelector(":scope > .line").classList.add("focused");
  const area = el("textarea", { class: "editing", rows: "1", spellcheck: "true", "aria-label": "Row text" });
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
  const r = id && rows.get(id);
  if (r && r.element) r.element.querySelector(":scope > .line").classList.remove("focused");
  if (r) showRow(id);
}

// Name a row, so that `[[name]]` in its parent's text puts it there.
function nameRow(id) {
  const r = rows.get(id);
  const line = r.element.querySelector(":scope > .line");
  const input = el("input", { class: "naming", placeholder: "name", value: r.place.name || "", size: "12",
    "aria-label": "Row name", pattern: "[A-Za-z0-9_-]*" });
  line.querySelector(":scope > .name").replaceWith(input);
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

// The rows as they appear on screen, top to bottom.
function visibleRows() { return [...outline.querySelectorAll(".row")].map(e => e.dataset.id); }

function addRow(parent, after) {
  const list = childrenOf(parent).map(([k, r]) => [k, r.place.rank]);
  const at = after === null ? -1 : list.findIndex(([k]) => k === after);
  const lo = at >= 0 ? list[at][1] : [];
  const hi = at + 1 < list.length ? list[at + 1][1] : null;
  const id = crypto.randomUUID().replaceAll("-", "").slice(0, 12);
  const place = { id, parent, rank: between(lo, hi) };
  rows.set(id, { place, text: new Text(), blocks: [] });
  change({ add: place });
  focused = null;
  editingArea = null;
  render();
  edit(id);
}

function move(id, parent, rank) {
  const r = rows.get(id);
  r.place = { ...r.place, parent, rank };
  change({ move: r.place });
  redraw();
}

// The column of the cursor in its line, so moving up and down keeps it.
function column(area) { return area.selectionStart - area.value.lastIndexOf("\n", area.selectionStart - 1) - 1; }

function keys(e, id, area) {
  const r = rows.get(id);
  const sib = id === zoom ? [] : siblings(id);
  const i = sib.indexOf(id);
  const order = visibleRows();
  const k = order.indexOf(id);
  if (e.altKey && e.key === "ArrowRight") {
    e.preventDefault();
    zoomTo(id);
  } else if (e.altKey && e.key === "ArrowLeft") {
    e.preventDefault();
    if (zoom) zoomTo(rows.get(zoom).place.parent);
  } else if (e.key === "ArrowUp" && !e.shiftKey && !area.value.slice(0, area.selectionStart).includes("\n") && k > 0) {
    // Up from the first line goes to the row above, at the same column of its last line.
    e.preventDefault();
    const target = order[k - 1];
    const text = rows.get(target).text.toString();
    edit(target, text.lastIndexOf("\n") + 1 + Math.min(column(area), text.length - text.lastIndexOf("\n") - 1));
  } else if (e.key === "ArrowDown" && !e.shiftKey && !area.value.slice(area.selectionEnd).includes("\n") && k + 1 < order.length) {
    // Down from the last line goes to the row below, at the same column of its first line.
    e.preventDefault();
    const target = order[k + 1];
    const text = rows.get(target).text.toString();
    const first = text.indexOf("\n") < 0 ? text.length : text.indexOf("\n");
    edit(target, Math.min(column(area), first));
  } else if (e.key === "Enter" && !e.shiftKey && area.selectionStart === area.value.length && !openFence(area.value)) {
    // Enter at the end makes a new row, except inside a code block that is still open.
    e.preventDefault();
    // In the title, a new row goes first below it.
    if (id === zoom) addRow(zoom, null); else addRow(r.place.parent, id);
  } else if (e.key === "Tab" && !e.shiftKey && i > 0) {
    // Indent: the row goes last under the row above it.
    e.preventDefault();
    const under = sib[i - 1];
    const last = childrenOf(under).pop();
    move(id, under, between(last ? last[1].place.rank : [], null));
  } else if (e.key === "Tab" && e.shiftKey && r.place.parent && r.place.parent !== zoom) {
    // Outdent: the row goes right after its parent.
    e.preventDefault();
    const parent = rows.get(r.place.parent);
    const uncles = childrenOf(parent.place.parent);
    const at = uncles.findIndex(([k]) => k === r.place.parent);
    const next = uncles[at + 1];
    move(id, parent.place.parent, between(parent.place.rank, next ? next[1].place.rank : null));
  } else if (e.key === "Tab") {
    e.preventDefault();
  } else if (e.key === "Backspace" && area.value === "" && childrenOf(id).length === 0 && id !== zoom) {
    e.preventDefault();
    const before = k > 0 ? order[k - 1] : null;
    rows.delete(id);
    focused = null;
    editingArea = null;
    change({ remove: id });
    render();
    if (before) edit(before);
  } else if (e.key === "Escape") {
    area.blur();
  }
}

// ---- Dragging rows -----------------------------------------------------------------------------------

let dragging = null;
function dragStart(e, id) {
  dragging = id;
  e.dataTransfer.effectAllowed = "move";
  e.dataTransfer.setData("text/plain", plainLabel(id));
  rows.get(id).element.classList.add("dragging");
}
function dragEnd() {
  if (dragging && rows.get(dragging)?.element) rows.get(dragging).element.classList.remove("dragging");
  dragging = null;
  for (const l of outline.querySelectorAll(".drop-before, .drop-after, .drop-inside")) l.classList.remove("drop-before", "drop-after", "drop-inside");
}

// Where a drop over a row puts the dragged row: before it, after it, or inside it as its last child.
function dropPlace(e, line) {
  const box = line.getBoundingClientRect();
  const y = (e.clientY - box.top) / box.height;
  if (y < 0.3) return "before";
  if (y > 0.7 && e.clientX - box.left < box.width / 2) return "after";
  return y > 0.7 || e.clientX - box.left >= box.width / 2 ? "inside" : "after";
}

function dragOver(e, id, line) {
  if (!dragging || dragging === id || ancestors(id).includes(dragging)) return;
  e.preventDefault();
  e.dataTransfer.dropEffect = "move";
  const where = id === zoom ? "inside" : dropPlace(e, line);
  line.classList.remove("drop-before", "drop-after", "drop-inside");
  line.classList.add("drop-" + where);
}

function drop(e, id, line) {
  const moving = dragging;
  dragEnd();
  if (!moving || moving === id || ancestors(id).includes(moving)) return;
  e.preventDefault();
  const where = id === zoom ? "inside" : dropPlace(e, line);
  if (where === "inside") {
    const last = childrenOf(id).filter(([k]) => k !== moving).pop();
    move(moving, id, between(last ? last[1].place.rank : [], null));
  } else {
    const target = rows.get(id);
    const list = childrenOf(target.place.parent).filter(([k]) => k !== moving);
    const at = list.findIndex(([k]) => k === id);
    const lo = where === "before" ? (at > 0 ? list[at - 1][1].place.rank : []) : target.place.rank;
    const hi = where === "before" ? target.place.rank : (at + 1 < list.length ? list[at + 1][1].place.rank : null);
    move(moving, target.place.parent, between(lo, hi));
  }
}

// ---- Choosing a kind of block from the type ---------------------------------------------------------

// Markdown that starts each kind of block. The kinds come from the schema the server sends, so a new
// constructor appears in the menu as soon as the server's type has it.
const starters = {
  paragraph: "", heading: "# ", code: "```\n\n```", rule: "---", quote: "> ", list: "- ",
  table: "| a | b |\n| - | - |\n|  |  |", diagram: "```penrose\n\n```", define: "```latex-macros\n\n```",
  hole: "[[name]]", raw: "",
  dataset: "```dataset name=data\nlabel,value\na,1\nb,2\n```",
  chart: "```chart\ntype: bar\ndata: data\nx: label\ny: value\n```",
  include: "```include\nhttps://github.com/OWNER/REPO/blob/main/post.md\n```",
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
    editingArea = null;
    zoomFromAddress();
    render();
    // Until the server says otherwise, nothing is proposed. (An empty sharing state may not be sent.)
    sharing = { members: [], proposed: false };
    showSharing();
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
    // Rows below may use this row's definitions, and charts anywhere may use its datasets.
    for (const [id] of rows) if (id !== event.rendered.row && id !== focused) showRow(id);
  } else if (event.sharing) {
    sharing = event.sharing;
    showSharing();
    if (event.sharing.news) say(event.sharing.news);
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

// Preview: the row zoomed into, or the first row, with its named rows put in place. Click again to hide it.
document.getElementById("compose").addEventListener("click", async () => {
  const preview = document.getElementById("preview");
  if (!preview.hidden) { preview.hidden = true; return; }
  const row = zoom || (childrenOf("")[0] || [])[0];
  if (!row) return;
  const response = await fetch(api + "/compose?row=" + encodeURIComponent(row), withAuth());
  const composed = ComposedMessage.toObject(ComposedMessage.decode(new Uint8Array(await response.arrayBuffer())), { arrays: true });
  preview.replaceChildren(...blocks(composed.blocks, definitions(row)));
  preview.hidden = false;
  preview.scrollIntoView({ behavior: "smooth" });
});

// ---- Sharing publicly, only when everyone who has edited agrees ----------------------------------------

let me = null;            // the signed-in user
let sharing = null;       // the latest sharing state from the server

async function share(action, details = {}) {
  await flush();
  const r = await fetch(api + "/share", withAuth({ method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ action, ...details }) }));
  if (!r.ok) { say(await r.text(), true); return false; }
  return true;
}

// A page name from some text: lowercase words joined by hyphens.
const slug = text => text.toLowerCase().normalize("NFKD").replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 60);

// Where and what to share: a namespace, a page name, and the whole notebook or the row zoomed into.
async function shareForm() {
  const banner = document.getElementById("proposal");
  const r = await fetch(server + "/api/editor/namespaces", withAuth());
  const spaces = r.ok ? await r.json() : [me.login];
  const select = el("select", { "aria-label": "Namespace" }, spaces.map(s => el("option", { value: s }, s ? "/" + s + "/" : "/ (the site)")));
  // A notebook in a namespace is shared there unless someone picks another.
  const [home, short] = notebook.includes("/") ? notebook.split("/") : [me.login, notebook];
  if (spaces.includes(home)) select.value = home;
  const start = zoom ? plainLabel(zoom) : short;
  const name = el("input", { value: slug(start) || short, "aria-label": "Page name", pattern: "[a-z0-9_-]+", required: "" });
  const whole = el("input", { type: "checkbox" });
  whole.checked = !zoom;
  const scope = zoom ? el("label", { class: "check" }, whole, " The whole notebook, not just this row") : null;
  const address = el("code", { class: "address" });
  const update = () => { address.textContent = !select.value && name.value === "index" ? "/ (the front page)"
    : "/" + (select.value ? select.value + "/" : "") + (name.value || "…"); };
  select.addEventListener("change", update); name.addEventListener("input", update); update();
  const form = el("form", { class: "share-form", onsubmit: async e => {
    e.preventDefault();
    const ok = await share("propose", { space: select.value, page: name.value, root: zoom && !whole.checked ? zoom : "" });
    if (ok) banner.hidden = true;
  } },
    el("strong", {}, "Share publicly"),
    el("div", { class: "fields" }, select, name),
    scope,
    el("div", { class: "who" }, "It will be at ", address, (sharing.members || []).length > 1
      ? " once everyone who has edited this notebook agrees." : "."),
    el("button", { class: "primary", type: "submit" }, (sharing.members || []).length > 1 ? "Propose" : "Share"),
    el("button", { type: "button", onclick: () => { banner.hidden = true; } }, "Cancel"));
  banner.replaceChildren(form);
  banner.hidden = false;
  name.focus();
}

function showSharing() {
  const bar = document.getElementById("sharing");
  const banner = document.getElementById("proposal");
  if (!sharing || !me) { bar.replaceChildren(); banner.hidden = true; return; }
  const members = sharing.members || [];
  const mine = members.find(m => m.id === me.id);
  const others = members.filter(m => m.id !== me.id);
  if (!sharing.proposed) {
    bar.replaceChildren(el("button", { type: "button", onclick: () => shareForm(),
      title: others.length ? "Ask everyone who has edited this notebook to agree to share it publicly"
        : "Put this notebook on the public site" }, "Share publicly"));
  } else bar.replaceChildren();
  // The pages this notebook has put on the site, each of which anyone who has edited it can take down.
  const published = sharing.published || [];
  if (published.length) {
    const list = el("span", { class: "published" }, "Public at");
    for (const p of published) list.append(" ", el("a", { href: "/" + (p === "index" ? "" : p), target: "_blank" }, "/" + (p === "index" ? "" : p)),
      el("button", { type: "button", class: "link", title: "Take this page off the site",
        onclick: () => share("unpublish", { page: p }) }, "take down"));
    bar.prepend(list);
  }
  const parts = [];
  if (sharing.proposed) {
    const approved = members.filter(m => m.approved).map(m => m.login);
    const waiting = members.filter(m => !m.approved).map(m => m.login);
    parts.push(el("div", { class: "who" },
      el("strong", {}, `${sharing.proposer || "Someone"} proposed sharing ${sharing.root ? "a row of this notebook" : "this notebook"} publicly as `),
      el("code", { class: "address" }, "/" + (sharing.space ? sharing.space + "/" : "") + sharing.page), ". ",
      el("span", { class: "people" }, approved.length ? `Approved: ${approved.join(", ")}.` : "",
        waiting.length ? ` Waiting for ${waiting.join(", ")}.` : "")));
    if (mine && !mine.approved) parts.push(el("button", { class: "primary", type: "button", onclick: () => share("approve") }, "Approve"));
    // Everyone has agreed, but sharing did not finish: try again.
    else if (waiting.length === 0) parts.push(el("button", { class: "primary", type: "button", onclick: () => share("approve") }, "Publish now"));
    parts.push(el("button", { type: "button", onclick: () => share("decline") },
      mine && mine.approved ? "Withdraw" : "Decline"));
  } else if (sharing.news) {
    parts.push(el("div", { class: "who" }, sharing.news,
      ...(sharing.pages || []).map(p => [" ", el("a", { href: "/" + p, target: "_blank" }, "/" + p)]).flat()));
    parts.push(el("button", { type: "button", onclick: () => { banner.hidden = true; } }, "Dismiss"));
  }
  banner.replaceChildren(...parts);
  banner.hidden = parts.length === 0;
}

(async () => {
  const proto = await (await fetch(server + "/_pudding/editor.proto?v=" + document.body.dataset.version)).text();
  const root = protobuf.parse(proto).root;
  EventMessage = root.lookupType("pudding.editor.Event");
  SubmitMessage = root.lookupType("pudding.editor.Submit");
  ComposedMessage = root.lookupType("pudding.editor.Composed");
  const who = await fetch(server + "/api/auth/me", withAuth());
  if (who.ok) me = await who.json();
  connect();
})();
