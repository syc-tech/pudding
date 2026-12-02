// Typesets math and draws diagrams on published pages, from the copies of KaTeX and Penrose served with
// the site. Without script, the LaTeX and Penrose sources stay readable.
for (const span of document.querySelectorAll("span.math")) {
  try {
    window.katex.render((span.dataset.macros || "") + span.textContent, span,
      { displayMode: span.classList.contains("display"), throwOnError: false });
  } catch (_) { /* the source stays */ }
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
