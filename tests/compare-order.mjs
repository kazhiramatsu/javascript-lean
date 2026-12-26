// Compare all four operators directly. Node does not expose the internal
// Number::lessThan primitive. Its undefined case is checked separately.
import assert from "node:assert/strict";

const data = new DataView(new ArrayBuffer(8));
const sign = 1n << 63n;
const unit = 1n << 52n;
const requests = [];
const expected = [];
const counts = { bits: 0, int: 0, nat: 0 };
function unpack(word) {
  data.setBigUint64(0, word, false);
  return data.getFloat64(0, false);
}
function pair(kind, a, b) {
  const x = kind === "bits" ? unpack(a) : Number(a);
  const y = kind === "bits" ? unpack(b) : Number(b);
  const primitive = Number.isNaN(x) || Number.isNaN(y) ? "undefined" : x < y;
  requests.push([kind, a, b].join(" "));
  expected.push([primitive, x < y, x > y, x <= y, x >= y, x === y, Object.is(x, y)].join(" "));
  counts[kind]++;
}

// Traverse every exponent boundary on both sides of zero. Include an
// interior fraction, its neighbor, a self-comparison and the opposite sign.
for (let e = 0n; e < 2048n; e++) {
  for (const s of [0n, sign]) {
    const first = s + e * unit;
    const last = first + unit - 1n;
    const interior = first + 1n + (e * 0x9e3779b97f4a7c15n) % (unit - 2n);
    pair("bits", first, first + 1n);
    pair("bits", interior + 1n, interior);
    pair("bits", interior, interior);
    pair("bits", last, last - 1n);
    pair("bits", first, first ^ sign);
    if (e !== 2047n) pair("bits", last, last + 1n);
  }
}
const specials = [
  0n, 1n, unit - 1n, unit, 1023n * unit, 1076n * unit, 2047n * unit - 1n,
  2047n * unit, 2047n * unit + 1n, 0x7ff8000000000000n, sign - 1n,
].flatMap(n => [n, n + sign]);
for (const a of specials) for (const b of specials) pair("bits", a, b);

const edge = 1n << 53n;
const cutoff = (1n << 1024n) - (1n << 970n);
const lengths = [
  0n, 1n, 2n, 3n, (1n << 32n) - 1n, edge - 1n, edge, edge + 1n, edge + 2n, edge + 3n,
  1n << 1023n, cutoff - 1n, cutoff, cutoff + 1n, 1n << 1024n, 1n << 2000n,
];
for (const a of lengths) for (const b of lengths) pair("nat", a, b);
const integers = [...new Set(lengths.flatMap(n => [n, -n]))];
for (const a of integers) for (const b of integers) pair("int", a, b);

export function compareOrder(run) {
  const actual = run("NumberOrderCases", requests);
  assert.equal(actual.length, expected.length);
  for (let i = 0; i < expected.length; i++) {
    assert.equal(actual[i], expected[i], "Number order mismatch for " + requests[i]);
  }
  return { ...counts, matches: expected.length };
}
