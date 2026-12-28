// These examples correspond to Test262TypedJoinResizeTests.lean. Run the
// complete sequence in a fresh realm, including the visible new length,
// the converted separator and a third read after the shrink.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const source = `
const buffer = new ArrayBuffer(3,{maxByteLength:7});
const a = new Uint8Array(buffer);
a[0] = 7; a[1] = 8; a[2] = 9;
let calls = 0;
const grow = { toString() {
  ++calls;
  buffer.resize(5);
  if (a[3] !== 0 || a[4] !== 0) throw Error("nonzero extension");
  a[3] = 1; a[4] = 2;
  return "/";
} };
const shrink = { toString() { ++calls; buffer.resize(1); return ":"; } };
const repeat = { toString() { ++calls; return ":"; } };
const trace = [];
for (const sep of [grow,shrink,repeat]) {
  const text = a.join(sep);
  trace.push([text, a.length, calls, ...a]);
}
trace;
`;

export function compareResizeJoin() {
  const expected = [
    ["7/8/9", 5, 1, 7,8,9,1,2],
    ["7::::", 1, 2, 7],
    ["7", 1, 3, 7],
  ];
  let checked = 0;
  for (const strict of [false,true]) {
    const ctx = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
    const script = new Script((strict ? '"use strict";\n' : "") + source, { filename:"join-resize.js" });
    const trace = script.runInContext(ctx, { timeout:1000 });
    assert.deepEqual(Array.from(trace, row => Array.from(row)), expected);
    checked += expected.length;
  }
  return checked;
}
