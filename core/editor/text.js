// The browser's copy of PuddingCore.Text and PuddingCore.Rank. It must order characters exactly as the
// server does, so tests/text_check.mjs compares it with the Lean version.
(function (exports) {
  "use strict";

  const key = id => id.clock + ":" + id.site;
  // Characters typed after the same character go newest first.
  const newer = (a, b) => (b.id.clock - a.id.clock) || (b.id.site - a.id.site);

  class Text {
    constructor() {
      this.chars = new Map();     // key -> { id, after, ch }
      this.children = new Map();  // key of the character typed after ("" for the start) -> chars
      this.deleted = new Set();
      this.maxClock = 0;
      this.cache = null;
    }

    insert(id, after, ch) {
      const k = key(id);
      if (this.chars.has(k)) return;
      const c = { id, after, ch };
      this.chars.set(k, c);
      const parent = after ? key(after) : "";
      if (!this.children.has(parent)) this.children.set(parent, []);
      this.children.get(parent).push(c);
      this.maxClock = Math.max(this.maxClock, id.clock);
      this.cache = null;
    }

    remove(id) {
      this.deleted.add(key(id));
      this.maxClock = Math.max(this.maxClock, id.clock);
      this.cache = null;
    }

    // Every visible character in order, with its id.
    visible() {
      if (this.cache) return this.cache;
      const out = [];
      const stack = [...(this.children.get("") || [])].sort(newer).reverse();
      while (stack.length) {
        const c = stack.pop();
        if (!this.deleted.has(key(c.id))) out.push(c);
        const kids = this.children.get(key(c.id));
        if (kids) for (const k of [...kids].sort(newer).reverse()) stack.push(k);
      }
      this.cache = out;
      return out;
    }

    toString() { return this.visible().map(c => c.ch).join(""); }

    // Apply edits as the protocol sends them: runs of typed text, and deletions.
    apply(edits) {
      for (const e of edits) {
        if (e.insert) {
          const first = e.insert.id;
          let after = e.insert.after || null;
          let n = 0;
          for (const ch of e.insert.text) {
            const id = { clock: Number(first.clock) + n, site: Number(first.site) };
            this.insert(id, after && { clock: Number(after.clock), site: Number(after.site) }, ch);
            after = id;
            n++;
          }
        } else if (e.delete) {
          this.remove({ clock: Number(e.delete.clock), site: Number(e.delete.site) });
        }
      }
    }

    // Type `s` at a visible position. Returns the edit to send.
    typeAt(site, index, s) {
      if (!s) return [];
      const shown = this.visible();
      const after = index > 0 ? shown[index - 1].id : null;
      const first = { clock: this.maxClock + 1, site };
      const edit = { insert: { id: first, after, text: s } };
      this.apply([edit]);
      return [edit];
    }

    // Delete `count` visible characters from a position. Returns the edits to send.
    deleteAt(index, count) {
      const edits = this.visible().slice(index, index + count).map(c => ({ delete: c.id }));
      this.apply(edits);
      return edits;
    }

    // The edits that turn the current text into `next`, found by their common start and end.
    diff(site, next) {
      const now = this.toString();
      const a = [...now], b = [...next];
      let start = 0;
      while (start < a.length && start < b.length && a[start] === b[start]) start++;
      let end = 0;
      while (end < a.length - start && end < b.length - start && a[a.length - 1 - end] === b[b.length - 1 - end]) end++;
      const removed = this.deleteAt(start, a.length - start - end);
      const typed = this.typeAt(site, start, b.slice(start, b.length - end).join(""));
      return removed.concat(typed);
    }

    // The id of the character before a position, so a cursor can follow remote edits.
    anchor(index) { return index > 0 ? key(this.visible()[index - 1].id) : null; }
    position(anchor) {
      if (anchor === null) return 0;
      const i = this.visible().findIndex(c => key(c.id) === anchor);
      return i < 0 ? null : i + 1;
    }
  }

  // A position after `lo` and before `hi`, as PuddingCore.Rank.between computes it.
  function between(lo, hi) {
    if (hi === null || hi === undefined) return lo.length === 0 ? [1] : [lo[0] + 1];
    if (lo.length === 0) {
      if (hi.length === 0) return [1];
      const [y, ...ys] = hi;
      if (y > 1) return [1];
      if (y === 1) return [0, 1];
      return [0, ...between([], ys)];
    }
    if (hi.length === 0) return [lo[0] + 1];
    const [x, ...xs] = lo, [y, ...ys] = hi;
    if (x === y) return [x, ...between(xs, ys)];
    if (x + 1 < y) return [x + 1];
    return [x, ...between(xs, null)];
  }

  function compareRanks(a, b) {
    for (let i = 0; i < Math.min(a.length, b.length); i++) if (a[i] !== b[i]) return a[i] - b[i];
    return a.length - b.length;
  }

  // Whether a row ends inside a fenced code block that is still open, as the server's Markdown reader
  // (MD4C) sees it: a line typed after the text would be part of the block. A fence is three or more
  // backticks or tildes, indented by at most three spaces; a backtick fence's info has no backtick. It is
  // closed by a line of only the same character, at least as many, indented by at most three spaces and
  // followed by nothing but spaces (MD4C does not allow a tab there, though CommonMark does).
  // tests/text_check.mjs compares this with MD4C on rows without lists or quotes; a fence inside a list
  // item or a quote is read here as if it were outside it.
  function openFence(text) {
    let open = null;
    for (const line of text.split("\n")) {
      const m = /^( {0,3})(`{3,}|~{3,})(.*)$/.exec(line);
      if (open) {
        if (m && m[2][0] === open[0] && m[2].length >= open.length && /^ *$/.test(m[3])) open = null;
      } else if (m && !(m[2][0] === "`" && m[3].includes("`"))) {
        open = m[2];
      }
    }
    return open !== null;
  }

  exports.Text = Text;
  exports.openFence = openFence;
  exports.between = between;
  exports.compareRanks = compareRanks;
})(typeof module !== "undefined" ? module.exports : (window.PuddingText = {}));
