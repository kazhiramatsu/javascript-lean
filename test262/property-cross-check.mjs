// Reconstruct the complete Lean catalogue from the pinned engine's
// Unicode 16 predicates and versioned UCD deltas. Use this once in the
// independent proof job instead of repeating the scan on every worker.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { entriesSource, subtract, union } from "./property-ucd.mjs";
import data from "./property-additions.json" with { type: "json" };

export function alphabet(intervals) {
  return intervals.map(([first,last]) => {
    const width = first >= 65536 ? 2 : 1;
    assert.ok(first <= last && last < 0x110000 && (width === 2 || last < 65536));
    assert.ok(first >= 0xdc00 || last < 0xdc00);
    let input = "";
    for (let i = first; i <= last; i += 8192) {
      const ns = Array.from({ length: Math.min(8192,last+1-i) }, (_,k) => i+k);
      input += String.fromCodePoint(...ns);
    }
    assert.equal(input.length,(last+1-first)*width);
    return { first, width, input };
  });
}

export function engineIntervals(name, blocks) {
  const re = new RegExp("\\p{" + name + "}+", "gu");
  const rows = [];
  for (const { first,width,input } of blocks) {
    for (const m of input.matchAll(re)) {
      const lo = first + m.index/width;
      const hi = lo + m[0].length/width - 1;
      assert.ok(Number.isInteger(lo) && Number.isInteger(hi), name);
      rows.push([lo,hi]);
    }
  }
  return union(rows);
}

export function restore(record, blocks) {
  const { names, add = [], remove = [] } = record;
  if (record.introduced) {
    for (const name of names) assert.throws(() => new RegExp("\\p{" + name + "}", "u"),SyntaxError);
    return { names, intervals: record.intervals };
  }
  const intervals = engineIntervals(names[0],blocks);
  assert.deepEqual(subtract(remove,intervals), [], names[0]);
  assert.deepEqual(subtract(add,intervals), add, names[0]);
  return { names, intervals: union([...subtract(intervals,remove),...add]) };
}

export function checkCatalogue() {
  assert.equal(process.versions.unicode,"16.0");
  const blocks = alphabet([[0,0xdbff],[0xdc00,0xdfff],[0xe000,65535],[65536,0x10ffff]]);
  const entries = data.properties.map(record => restore(record,blocks));
  const expected = entriesSource(entries,data.license);
  const hash = text => createHash("sha256").update(text).digest("hex");
  for (const [name,source] of expected) {
    const file = readFileSync(new URL("../lean/" + name + ".lean",import.meta.url));
    assert.equal(hash(file),hash(source),name);
  }
  console.log("Reconstructed",entries.length,"Unicode properties using",blocks.length,"code point ranges");
}

if (import.meta.main) checkCatalogue();
