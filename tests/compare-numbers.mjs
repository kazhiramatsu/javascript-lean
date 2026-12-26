// Finite cross-check. The semantic comparison of NaNs never observes
// their payload. DataView provides raw encodings for all other values.
import assert from "node:assert/strict";

const raw = new DataView(new ArrayBuffer(8));
const sign = 1n << 63n;
const quietNaN = 0x7ff8000000000000n;
const unit = 1n << 52n;
const requests = [];
const expected = [];
const counts = { bits: 0, pair: 0, integer: 0 };

function fromBits(bits) {
  raw.setBigUint64(0, bits, false);
  return raw.getFloat64(0, false);
}
function toBits(x) {
  if (Number.isNaN(x)) return quietNaN;
  raw.setFloat64(0, x, false);
  return raw.getBigUint64(0, false);
}
function observe(x) {
  return [toBits(x), Number.isNaN(x), Number.isFinite(x), x === 0, Boolean(x), toBits(-x)];
}
function add(kind, args, row) {
  counts[kind]++;
  requests.push([kind, ...args].join(" "));
  expected.push(row.join(" "));
}
function pair(a, b) {
  const x = fromBits(a), y = fromBits(b);
  add("pair", [a, b], [x === y, Object.is(x, y), new Set([x]).has(y)]);
}

// All exponent fields, both signs, and fractions straddling the quiet bit.
for (let exponent = 0n; exponent < 2048n; exponent++) {
  const base = exponent * unit;
  const middle = unit >> 1n;
  for (const fraction of [0n, 1n, middle - 1n, middle, unit - 1n]) {
    const bits = base + fraction;
    for (const word of [bits, bits + sign]) add("bits", [word], observe(fromBits(word)));
    pair(bits, bits);
    pair(bits, bits + sign);
    pair(bits, bits + 1n);
  }
}

// Ordered pairs include distinct NaN signs and payloads, both signed
// zeros, threshold subnormals and the largest finite numbers.
const specials = [
  0n, 1n, unit - 1n, unit, 1023n * unit, 1076n * unit, 2047n * unit - 1n,
  2047n * unit, 2047n * unit + 1n, quietNaN, quietNaN + 7n, sign - 1n,
].flatMap(n => [n, n + sign]);
for (const a of specials) for (const b of specials) pair(a, b);

// Exact integers on both sides of half-ULP boundaries. Include the
// transition to infinity and values too large for any finite Number.
const integers = new Set([0n, 1n << 2000n]);
function addBoth(n) {
  integers.add(n);
  integers.add(-n);
}
for (const e of [0, 1, 2, 31, 51, 52, 53, 54, 55, 63, 64, 127, 255, 511, 1022, 1023, 1024]) {
  const power = 1n << BigInt(e);
  const step = 1n << BigInt(Math.max(0, e - 52));
  for (const offset of [0n, -step / 4n, step / 2n, 3n * step / 2n]) {
    for (let delta = -2n; delta <= 2n; delta++) addBoth(power + offset + delta);
  }
}
for (const z of integers) add("integer", [z], observe(Number(z)));

export function compareNumbers(run) {
  const actual = run("NumberCases", requests);
  assert.equal(actual.length, requests.length);
  for (let i = 0; i < expected.length; i++) {
    assert.equal(actual[i], expected[i], "Number mismatch for " + requests[i]);
  }
  return { ...counts, matches: expected.length };
}
