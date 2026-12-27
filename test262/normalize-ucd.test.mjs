import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import test from "node:test";
import { generate, inputs, previous, sections } from "./normalize-ucd.mjs";
import additions from "./normalize-additions.json" with { type: "json" };

const limit = 0x110000;
const bytes = s => createHash("sha256").update(s).digest("hex");
const sizes = {canonical:2081, tagged:3833, classes:968, primary:961};
const counts = {canonical:0, tagged:1, classes:34, primary:0};

function readTable(name) {
  const file = "../lean/ObjectStringNormalize" + sections[name][0] + ".lean";
  const source = readFileSync(new URL(file, import.meta.url), "utf8");
  for (const [path, hash] of Object.entries(inputs))
    assert.ok(source.includes(path + " SHA256 " + hash));
  const entries = [];
  for (const [,a,b,c,alt,tail] of source.matchAll(/\(\.node (\d+) (\d+) (\d+) (true|false) \[([\d,]*)\]/g)) {
    const lo = +a, hi = +b, rest = JSON.parse("[" + tail + "]");
    for (let n = lo; n <= hi; n += alt === "true" ? 2 : 1)
      entries.push([n, [+c + n - lo, ...rest]]);
  }
  entries.sort(([a],[b]) => a-b);
  assert.equal(entries.length, sizes[name]);
  const current = new Map(entries);
  assert.equal(current.size, entries.length);
  const license = source.split(inputs["LICENSE.txt"] + "\n\n")[1].split("\n-/")[0];
  assert.equal(bytes(generate(entries, name, license)), bytes(source));
  const baseline = new Map(current);
  assert.equal(additions.extra[name].length, counts[name]);
  for (const [key, values] of additions.extra[name]) {
    assert.deepEqual(baseline.get(key), values);
    baseline.delete(key);
  }
  assert.equal(bytes(JSON.stringify([...baseline])), additions.baseline[name]);
  return {baseline, current};
}

function expand(tables, n, compat, remaining = 8) {
  assert.ok(remaining > 0, "mapping depth exhausted");
  if (0xac00 <= n && n < 0xd7a4) {
    const offset = n - 0xac00, lv = Math.floor(offset / 28), t = offset % 28;
    return [0x1100 + Math.floor(lv / 21), 0x1161 + lv % 21, ...(t ? [0x11a7 + t] : [])];
  }
  const children = tables.canonical.get(n) ?? (compat ? tables.tagged.get(n) : undefined);
  return children ? children.flatMap(c => expand(tables, c, compat, remaining-1)) : [n];
}

function ordered(tables, points) {
  const ccc = n => tables.classes.get(limit + n)?.[0] ?? 0;
  const out = [];
  for (const c of points) {
    let i = out.length;
    if (ccc(c)) while (i && ccc(out[i-1]) > ccc(c)) i--;
    out.splice(i, 0, c);
  }
  return String.fromCodePoint(...out);
}

test("the pinned Unicode tables, exclusions and two bounded decomposition passes are consistent", () => {
  assert.deepEqual(additions.previous, previous);
  const t = Object.fromEntries(Object.keys(sections).map(name => [name,readTable(name).current]));
  for (const [key,[n]] of t.primary) {
    const x = Math.floor(key / limit) - 1, y = key % limit;
    assert.deepEqual(t.canonical.get(n), [x,y]);
    assert.ok(!t.classes.has(limit+x) && !t.classes.has(limit+n));
  }
  for (const [n] of t.canonical) {
    assert.ok(!t.tagged.has(n));
    expand(t,n,false);
    expand(t,n,true);
  }
  for (const [n] of t.tagged) expand(t,n,true);
  for (const [,entry] of t.classes) {
    assert.equal(entry.length, 1);
    assert.ok(entry[0] > 0 && entry[0] < 256);
  }
});

test("Unicode 16 normalization agrees on each code point and each primary composite pair", () => {
  assert.equal(process.versions.unicode, "16.0");
  const old = Object.fromEntries(Object.keys(sections).map(name => [name,readTable(name).baseline]));
  for (let n = 0; n < limit; n++) {
    const text = String.fromCodePoint(n);
    const same = !old.canonical.has(n) && !(0xac00 <= n && n < 0xd7a4);
    const nfd = same ? text : ordered(old, expand(old,n,false));
    const nfkd = same && !old.tagged.has(n) ? text : ordered(old, expand(old,n,true));
    assert.equal(nfd, text.normalize("NFD"));
    assert.equal(nfkd, text.normalize("NFKD"));
  }
  for (const [key,[n]] of old.primary) {
    const pair = String.fromCodePoint(Math.floor(key / limit) - 1, key % limit);
    assert.equal(pair.normalize("NFC"), String.fromCodePoint(n));
  }
});
