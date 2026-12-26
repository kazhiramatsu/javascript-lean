// Only these reviewed functions can be called. No user module is loaded.
// Use throwing getters to make a missed own property observable even when
// a parent expression would otherwise discard its value.
import assert from "node:assert/strict";
import * as functions from "./controls.mjs";

const inputs = [
  undefined, null, false, true, 0n, 1n, -7n, 9007199254740993n,
  NaN, 0, -0, Infinity, -Infinity, 1, -2, Number.MIN_VALUE, Number.MAX_VALUE,
  "", "\0", "0", "\ud83d", "\ude00", "😀", "e\u0301", "1234567", "12345678", "A".repeat(40),
];
const view = new DataView(new ArrayBuffer(8));
function encode(value) {
  if (typeof value === "number") {
    if (Number.isNaN(value)) return "num:" + 0x7ff8000000000000n;
    view.setFloat64(0, value, false);
    return "num:" + view.getBigUint64(0, false);
  }
  if (typeof value === "bigint") return value + "n";
  if (typeof value === "string") {
    return "text:" + Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)).join(",");
  }
  return String(value);
}

const traps = ["length", ...Array.from({ length: 8 }, (_, i) => String(i))];
function observe(fn, input) {
  if (input == null) {
    try { return encode(fn(input)); }
    catch (error) {
      if (error instanceof TypeError) return "throw:TypeError";
      throw error;
    }
  }
  const proto = Object.getPrototypeOf(input);
  const keys = traps.filter(k => !(typeof input === "string" && k === "length"));
  const marker = {};
  let hit;
  const installed = [];
  let value;
  try {
    for (const key of keys) {
      assert.ok(!Object.hasOwn(proto, key));
      Object.defineProperty(proto, key, {
        configurable: true, get() { hit = key; throw marker; },
      });
      installed.push(key);
    }
    try { value = fn(input); }
    catch (error) {
      if (error !== marker) throw error;
    }
  } finally {
    for (const key of installed) delete proto[key];
  }
  return hit === undefined ? encode(value) : "prototype:" + hit;
}

export function compareControls(run, machine) {
  const rows = run("ControlCases", []);
  const expected = new Map();
  for (const [name, fn] of Object.entries(functions)) {
    for (const input of inputs) expected.set(name + "\t" + encode(input), observe(fn, input));
  }
  assert.equal(expected.size, Object.keys(functions).length * inputs.length);
  const rules = new Map();
  let inherited = 0, thrown = 0;
  for (const line of rows) {
    const [name, arg, actual, trace, extra] = line.split("\t");
    assert.equal(extra, undefined);
    const key = name + "\t" + arg;
    assert.ok(expected.has(key), key);
    assert.equal(actual, expected.get(key), key);
    expected.delete(key);
    if (actual.startsWith("prototype:")) inherited++;
    if (actual.startsWith("throw:")) thrown++;
    for (const rule of trace.split(",")) if (!rules.has(rule)) rules.set(rule, key);
  }
  assert.equal(expected.size, 0);
  const relation = machine.split("inductive Step ")[1].split("\n\n")[0];
  const tags = Array.from(relation.matchAll(/^  \| (\w+)\b/gm), m => m[1]);
  assert.deepEqual([...rules.keys()].sort(), tags.sort());
  assert.ok(inherited > 0 && thrown > 0);
  return { inputs: inputs.length, functions: Object.keys(functions).length,
    matches: rows.length, inherited, thrown, rules: Object.fromEntries(rules) };
}
