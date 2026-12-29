import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const plans = JSON.parse(readFileSync(new URL("./html-dda.json", import.meta.url), "utf8"));
const base = ["assert.js", "sta.js"];

// Keep the native host tied to explicitly reviewed positive Scripts.
// The repository's existing harness digest check precedes this boundary.
export function validateHTMLDDA(packet) {
  if (packet.action === "probe") {
    assert.deepEqual(packet, { action: "probe" });
    return;
  }
  const { action, row, source, mode, files } = packet;
  assert.equal(action, "run");
  assert.ok(Object.hasOwn(plans, row.path), "unregistered IsHTMLDDA path");
  assert.equal(row.phase, "positive");
  assert.ok(Array.isArray(row.features) && row.features.includes("IsHTMLDDA"));
  assert.deepEqual(row.flags, []);
  assert.deepEqual(row.includes, []);
  assert.deepEqual(row.modes, ["sloppy", "strict"]);
  assert.ok(row.modes.includes(mode));
  assert.deepEqual(row.harness, base);
  assert.deepEqual(files.map(item => item[0]), base);
  const { sha256, calls } = plans[row.path];
  assert.equal(typeof source, "string");
  assert.equal(row.sha256, sha256);
  assert.equal(createHash("sha256").update(source, "utf8").digest("hex"), sha256, "IsHTMLDDA source changed");
  const { helpers } = JSON.parse(readFileSync(new URL("./source-scripts.json", import.meta.url), "utf8"));
  for (const [name, text] of files) {
    assert.equal(typeof text, "string");
    assert.equal(createHash("sha256").update(text, "utf8").digest("hex"), helpers[name]);
  }
  assert.equal(calls.length, 3);
  assert.ok(calls.every(n => Number.isSafeInteger(n) && n >= 0));
  return calls;
}
