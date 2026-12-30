// The kernel derives operand order from syntax and checks this sequence.
// Fixed snippets use the operator in the exact realm of the Script.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const prefix = "test/built-ins/String/prototype/split/";
const probes = new Map([
  [prefix + "separator-undef-limit-custom.js", {
    operands: "[(2,32),(2,31),(2,16)]",
    source: "[2 ** 32, 2 ** 31, 2 ** 16]",
    exact: [4294967296, 2147483648, 65536],
  }],
  [prefix + "separator-undef-limit-zero.js", {
    operands: "[(2,32),(2,33)]",
    source: "[2 ** 32, 2 ** 33]",
    exact: [4294967296, 8589934592],
  }],
]);

function expected(path) {
  const probe = probes.get(path);
  assert.ok(probe, "unregistered split operator input " + path);
  return probe;
}

export function splitPowers(path) {
  return expected(path).operands;
}

export function requireSplitPowers(ctx, path) {
  const probe = expected(path);
  const result = new Script(probe.source).runInContext(ctx, { timeout: 1000 });
  checkSplitPowers(path,result);
}

export function checkSplitPowers(path, result) {
  assert.deepEqual(Array.from(result),expected(path).exact,path);
}
