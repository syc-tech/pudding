// Typesets math and draws diagrams on published pages, from the copies of KaTeX and Penrose served with
// the site. Without script, the LaTeX and Penrose sources stay readable.
for (const span of document.querySelectorAll("span.math")) {
  try {
    window.katex.render((span.dataset.macros || "") + span.textContent, span,
      { displayMode: span.classList.contains("display"), throwOnError: false });
  } catch (_) { /* the source stays */ }
}
// Charts are drawn from the datasets on the page.
for (const figure of document.querySelectorAll("figure.chart")) {
  const table = document.querySelector(`details.dataset[data-name="${CSS.escape(figure.dataset.dataset)}"] table`);
  if (!table || !window.PuddingCharts) continue;
  const columns = [...table.querySelectorAll("thead th")].map(th => th.textContent);
  const rows = [...table.querySelectorAll("tbody tr")].map(tr => [...tr.children].map(td => td.textContent));
  const drawn = window.PuddingCharts.draw({ kind: figure.dataset.kind, columns, rows, x: figure.dataset.x,
    y: figure.dataset.y, title: figure.dataset.title });
  if (typeof drawn !== "string") figure.prepend(drawn);
}
const figures = [...document.querySelectorAll("figure.penrose")].filter(f => f.dataset.domain && f.dataset.style);
if (figures.length) {
  // The same version as this script's address, so a new site never uses an old copy.
  import(new URL("./penrose.js" + new URL(import.meta.url).search, import.meta.url).href).then(async penrose => {
    for (const figure of figures) {
      try {
        // Penrose draws into the element it is given.
        const drawing = document.createElement("div");
        await penrose.diagram({ substance: figure.textContent, domain: figure.dataset.domain,
          style: figure.dataset.style, variation: figure.dataset.variation || "pudding" },
          drawing, async () => undefined);
        figure.replaceChildren(drawing);
      } catch (e) { figure.title = "The diagram could not be drawn: " + e; }
    }
  });
}
