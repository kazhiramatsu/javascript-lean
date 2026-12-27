import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import test from "node:test";
import { inputs, previous, rows, tables } from "./case-ucd.mjs";
import extra from "./case-additions.json" with { type: "json" };

const digest = value => createHash("sha256").update(value).digest("hex");

function extend(mapping, additional) {
  const old = new Map(mapping);
  for (const [code, points] of additional) {
    assert.ok(!old.has(code), "unexpected replacement of an earlier entry");
    old.set(code, points);
  }
  return [...old].sort(([a], [b]) => a - b);
}

test("the pinned Unicode 16 engine and the known additions rebuild the two full Unicode 17 maps", () => {
  assert.equal(process.versions.unicode, "16.0");
  const source = readFileSync(new URL("../lean/ObjectStringCaseData.lean", import.meta.url), "utf8");
  for (const [name, id] of Object.entries(inputs)) assert.ok(source.includes(name + " SHA256 " + id));
  assert.deepEqual(extra.previous, previous);
  const lower = [], upper = [];
  const points = s => Array.from(s, ch => ch.codePointAt(0));
  for (let n = 0; n <= 0x10ffff; n++) {
    const input = String.fromCodePoint(n);
    const down = input.toLowerCase(), up = input.toUpperCase();
    if (down !== input) lower.push([n, points(down)]);
    if (up !== input) upper.push([n, points(up)]);
  }
  assert.equal(digest(tables(lower, upper)), extra.baseline);
  const combined = tables(extend(lower, extra.lower), extend(upper, extra.upper));
  const actual = source.slice(source.indexOf("def lowercase"), source.indexOf("\n\ndef cased") + 1);
  assert.equal(digest(actual), digest(combined));
});

test("the interval representation preserves alternating rows, holes and multi-point results", () => {
  assert.deepEqual(rows([[8, [9]], [10, [11]], [12, [13]], [13, [14, 15]], [16, [18]]]), [
    [8, 12, 9, true, []], [13, 13, 14, false, [15]], [16, 16, 18, false, []],
  ]);
});

test("the final sigma context consumes case-ignorable characters before testing for a cased letter", () => {
  assert.equal("\u0345\u03A3".toLowerCase(), "\u0345\u03C3");
  assert.equal("A\u03A3\u0345".toLowerCase(), "a\u03C2\u0345");
  assert.equal("A\u180E\u03A3.B".toLowerCase(), "a\u180E\u03C3.b");
  assert.equal("\uD801A\uDC00".toLowerCase(), "\uD801a\uDC00");
});
