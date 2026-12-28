// Only the input path selects an expected sequence of calls. Lean
// recovers the sequence independently from the complete token stream.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const prefix = "test/built-ins/Array/prototype/";
const required = new Map([
  ["indexOf/15.4.4.14-3-7.js","[.length 5]"],
  ["indexOf/15.4.4.14-5-12.js","[.index 2]"],
  ["indexOf/15.4.4.14-5-16.js","[.index 2]"],
  ["lastIndexOf/15.4.4.15-3-7.js","[.length 5]"],
  ["lastIndexOf/15.4.4.15-5-12.js","[.index 2,.expected 2]"],
  ["lastIndexOf/15.4.4.15-5-16.js","[.index 2,.expected 2]"],
].map(([suffix,calls]) => [prefix+suffix,calls]));

export const searchPowers = path => required.get(path) ?? "[]";

export function requirePower(ctx,path) {
  // Use the intrinsic of this exact realm, before running the Script.
  const actual = new Script("Math.pow(2,32)").runInContext(ctx,{timeout:1000});
  assert.equal(actual,4294967296,path);
}
