// Checks that protobuf.js reads the Lean server's messages as `core/protocol/editor.proto` describes them.
// Usage: node tests/wire_check.mjs DIR. Reads DIR/lean.bin, writes DIR/js.bin and DIR/submit.bin.
import { createRequire } from "node:module";
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(join(here, "wire", "package.json"));
const protobuf = require("protobufjs");
const root = protobuf.loadSync(join(here, "..", "core", "protocol", "editor.proto"));
const Event = root.lookupType("pudding.editor.Event");
const Submit = root.lookupType("pudding.editor.Submit");

function frames(bytes) {
  const reader = protobuf.Reader.create(bytes);
  const out = [];
  while (reader.pos < reader.len) out.push(reader.bytes());
  return out;
}

function framed(messages) {
  const writer = protobuf.Writer.create();
  for (const m of messages) writer.bytes(m);
  return writer.finish();
}

function fail(message) {
  console.error(message);
  process.exit(1);
}

const dir = process.argv[2];
const events = frames(readFileSync(join(dir, "lean.bin"))).map(b => Event.decode(b));
const welcome = events[0].welcome;
if (!welcome || welcome.site.toString() !== "3" || welcome.rows.length !== 2) fail("welcome: " + JSON.stringify(events[0]));
const place = welcome.rows[1].place;
if (place.id !== "r2" || place.parent !== "r1" || place.rank.map(String).join() !== "0,1" || place.name !== "proof")
  fail("place: " + JSON.stringify(place));
if (welcome.rows[0].place.name != null && welcome.rows[0].place.name !== "") fail("an unnamed row has a name");
const block = welcome.rows[1].blocks[0].ctor;
if (block.name !== "Pudding.Block.paragraph") fail("block: " + JSON.stringify(welcome.rows[1].blocks[0]));
const shapes = welcome.blocks.shapes;
if (!shapes.length || !shapes[0].sum) fail("schema: " + JSON.stringify(welcome.blocks));
const inserted = events[1].applied.changes[0].text.edits[0].insert;
if (inserted.text !== "héllo ∑" || inserted.after) fail("insert: " + JSON.stringify(inserted));
const big = events[2].rendered.blocks[0].int;
if (big !== "-123456789012345678901234567890") fail("whole numbers: " + big);

writeFileSync(join(dir, "js.bin"), framed(events.map(e => Event.encode(e).finish())));
const submit = Submit.fromObject({
  site: 3, seq: 9,
  changes: [
    { add: { id: "r3", parent: "r1", rank: [2], name: "lemma" } },
    { text: { row: "r3", edits: [{ insert: { id: { clock: 40, site: 3 }, text: "a$b$" } }, { delete: { clock: 2, site: 0 } }] } },
    { remove: "r2" }],
  presence: { site: 3, user: "ada", row: "r3", cursor: 4 }
});
writeFileSync(join(dir, "submit.bin"), framed([Submit.encode(submit).finish()]));
console.log("protobuf.js read " + events.length + " events");
