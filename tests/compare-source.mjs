// Run generated strict modules in a separate realm with sentinel prototype
// getters. The independent Lean results arrive as plain data on stdin.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createContext, runInContext, SourceTextModule } from "node:vm";
import { sources } from "./sources.mjs";

const inputs = [undefined, null, false, true, 0n, 1n, -9n, 0, -0, NaN, Infinity, -Infinity, 0.5, "", "a", "\ud800", "😀", "abc😀efg", "abc😀efg!"];

function encode(v) {
  switch (typeof v) {
    case 'undefined': return 'u';
    case 'object': assert.equal(v, null); return 'n';
    case 'boolean': return v?'1':'0';
    case 'bigint': return 'b'+v;
    case 'number': {
      const bytes = Buffer.alloc(8);
      bytes.writeDoubleLE(Number.isNaN(v) ? NaN : v);
      return 'd' + bytes.readBigUInt64LE();
    }
    case 'string': return 's'+Array.from({length:v.length},(_,i)=>v.charCodeAt(i)).join(':');
    default: throw Error('unexpected output');
  }
}

const context = createContext({});
runInContext(`
  for (const constructor of [Boolean, BigInt, String, Number]) {
    for (const key of ["length", 0, 1, 2, 3, 4, 5, 6, 7]) {
      if (constructor === String && key === "length") continue;
      const tag = key === "length" ? "L" : key;
      Object.defineProperty(constructor.prototype, key, { get() { throw "P" + tag; } });
    }
  }
`, context);
const lines = readFileSync(0, "utf8").trimEnd().split("\n");
assert.equal(lines.length, sources.length);
let matches = 0;
let inherited = 0;
let thrown = 0;
for (const [index, source] of sources.entries()) {
  const m = new SourceTextModule(source, { context });
  await m.link(() => { throw Error("unexpected import"); });
  await m.evaluate();
  const expected = lines[index].split(",");
  assert.equal(expected.length, inputs.length);
  for (const [i, x] of inputs.entries()) {
    let actual;
    try {
      actual = encode(m.namespace.f(x));
    } catch (e) {
      if (typeof e === "string" && /^P[L0-7]$/.test(e)) {
        actual = e;
        inherited++;
      } else if (e.name === "TypeError") {
        actual = "E";
        thrown++;
      } else {
        throw e;
      }
    }
    assert.equal(actual, expected[i], source + " for " + encode(x));
    matches++;
  }
}
console.log(JSON.stringify({ modules: sources.length, inputs: inputs.length, matches, inherited, thrown }));
