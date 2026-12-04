// Checks that the browser's character merging and positions, core/editor/text.js, give exactly what the
// Lean code gives. Usage: node tests/text_check.mjs CASES.json (written by roomTests).
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const { Text, between, openFence } = require("../core/editor/text.js");

const cases = JSON.parse(readFileSync(process.argv[2], "utf8"));
let n = 0;
for (const c of cases.texts) {
  // In order, then with the edits shuffled: the text depends only on which edits there are.
  for (const shuffle of [false, true]) {
    const edits = [...c.edits];
    if (shuffle) for (let i = edits.length - 1; i > 0; i--) { const j = (i * 7919) % (i + 1); [edits[i], edits[j]] = [edits[j], edits[i]]; }
    const t = new Text();
    t.apply(edits);
    if (t.toString() !== c.text) { console.error(`text differs:\n  js:   ${t.toString()}\n  lean: ${c.text}`); process.exit(1); }
    n++;
  }
}
for (const r of cases.ranks) {
  const got = between(r.lo, r.hi);
  if (JSON.stringify(got) !== JSON.stringify(r.rank)) { console.error(`rank differs: ${JSON.stringify(r)} got ${got}`); process.exit(1); }
}
let wrong = cases.fences.filter(f => openFence(f.text) !== f.open);
for (const f of wrong.slice(0, 5)) console.error(`open fence differs (MD4C says ${f.open}): ${JSON.stringify(f.text)}`);
if (wrong.length) { console.error(`${wrong.length} of ${cases.fences.length} rows differ`); process.exit(1); }
console.log(`text.js agrees with Lean on ${n} edit histories, ${cases.ranks.length} positions and ${cases.fences.length} rows with code fences`);
