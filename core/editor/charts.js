// Draws a chart of a dataset as SVG: bar, line or scatter, from column x to column y. Shared by the
// editor and published pages, so a chart looks the same in both.
(function (exports) {
  "use strict";
  const NS = "http://www.w3.org/2000/svg";
  const make = (tag, attrs = {}, text) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
    if (text !== undefined) e.textContent = text;
    return e;
  };

  // Round numbers for an axis, from about `count` steps between lo and hi.
  function ticks(lo, hi, count = 5) {
    if (lo === hi) { lo -= 1; hi += 1; }
    const raw = (hi - lo) / count;
    const p = Math.pow(10, Math.floor(Math.log10(raw)));
    const step = [1, 2, 2.5, 5, 10].map(m => m * p).find(s => s >= raw) || raw;
    const out = [];
    for (let v = Math.ceil(lo / step) * step; v <= hi + step * 1e-9; v += step) out.push(+v.toFixed(10));
    return out;
  }
  const short = v => Math.abs(v) >= 1e6 ? (v / 1e6) + "M" : Math.abs(v) >= 1e3 ? (v / 1e3) + "k" : String(v);

  /** A chart as an SVG element, or an error message as a string. */
  function draw({ kind, columns, rows, x, y, title }) {
    const xi = columns.indexOf(x), yi = columns.indexOf(y);
    if (xi < 0) return `There is no column "${x}".`;
    if (yi < 0) return `There is no column "${y}".`;
    const points = rows.map(r => ({ label: r[xi], x: Number(r[xi]), y: Number(r[yi]) })).filter(p => Number.isFinite(p.y));
    if (!points.length) return `Column "${y}" has no numbers.`;
    const W = 560, H = 300, L = 52, R = 16, T = 28, B = 46;
    const svg = make("svg", { viewBox: `0 0 ${W} ${H}`, role: "img", class: "pudding-chart",
      "aria-label": title || `${y} by ${x}` });
    svg.append(make("title", {}, title || `${y} by ${x}`));
    const numericX = kind !== "bar" && points.every(p => Number.isFinite(p.x));
    const ys = points.map(p => p.y);
    const yt = ticks(Math.min(0, ...ys), Math.max(0, ...ys));
    const y0 = yt[0], y1 = yt[yt.length - 1];
    const sy = v => T + (H - T - B) * (1 - (v - y0) / (y1 - y0));
    let sx, xt;
    if (numericX) {
      const xs = points.map(p => p.x);
      xt = ticks(Math.min(...xs), Math.max(...xs));
      const x0 = xt[0], x1 = xt[xt.length - 1];
      sx = v => L + (W - L - R) * (v - x0) / (x1 - x0);
    } else {
      const band = (W - L - R) / points.length;
      sx = i => L + band * (i + 0.5);
      xt = null;
    }
    // Grid and axes.
    const axis = make("g", { class: "axis" });
    for (const v of yt) {
      axis.append(make("line", { x1: L, x2: W - R, y1: sy(v), y2: sy(v), class: v === 0 ? "zero" : "grid" }));
      axis.append(make("text", { x: L - 6, y: sy(v) + 4, "text-anchor": "end" }, short(v)));
    }
    const every = Math.max(1, Math.ceil(points.length / 12));
    if (numericX) for (const v of xt) axis.append(make("text", { x: sx(v), y: H - B + 18, "text-anchor": "middle" }, short(v)));
    else points.forEach((p, i) => { if (i % every === 0) axis.append(make("text", { x: sx(i), y: H - B + 18, "text-anchor": "middle" }, p.label)); });
    axis.append(make("text", { x: (L + W - R) / 2, y: H - 8, "text-anchor": "middle", class: "label" }, x));
    axis.append(make("text", { x: 14, y: (T + H - B) / 2, "text-anchor": "middle", class: "label",
      transform: `rotate(-90 14 ${(T + H - B) / 2})` }, y));
    svg.append(axis);
    // The data.
    const marks = make("g", { class: "marks" });
    const at = (p, i) => [numericX ? sx(p.x) : sx(i), sy(p.y)];
    if (kind === "bar") {
      const band = (W - L - R) / points.length, w = Math.max(2, band * 0.7);
      points.forEach((p, i) => {
        const top = Math.min(sy(p.y), sy(0)), h = Math.abs(sy(p.y) - sy(0));
        const bar = make("rect", { x: sx(i) - w / 2, y: top, width: w, height: Math.max(h, 1), rx: 2 });
        bar.append(make("title", {}, `${p.label}: ${p.y}`));
        marks.append(bar);
      });
    } else {
      const ordered = numericX ? points.map((p, i) => [p, i]).sort((a, b) => a[0].x - b[0].x) : points.map((p, i) => [p, i]);
      if (kind === "line") marks.append(make("polyline", { points: ordered.map(([p, i]) => at(p, i).join(",")).join(" "), fill: "none" }));
      for (const [p, i] of ordered) {
        const [cx, cy] = at(p, i);
        const dot = make("circle", { cx, cy, r: kind === "line" ? 3 : 4.5 });
        dot.append(make("title", {}, `${p.label}: ${p.y}`));
        marks.append(dot);
      }
    }
    svg.append(marks);
    svg.append(make("style", {}, `
      .pudding-chart { font: 11px system-ui, sans-serif; color: inherit; }
      .pudding-chart text { fill: currentColor; opacity: .7; }
      .pudding-chart .label { opacity: .9; font-weight: 600; }
      .pudding-chart .grid { stroke: currentColor; opacity: .12; }
      .pudding-chart .zero { stroke: currentColor; opacity: .4; }
      .pudding-chart rect, .pudding-chart circle { fill: #4f7cff; }
      .pudding-chart polyline { stroke: #4f7cff; stroke-width: 2; }`));
    return svg;
  }

  exports.draw = draw;
})(typeof module !== "undefined" ? module.exports : (window.PuddingCharts = {}));
