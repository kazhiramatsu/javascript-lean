import assert from "node:assert/strict";
import { Script } from "node:vm";

function selected(method, check) {
  return (method === "chunks" && check === "chunkSize-out-of-range")
    || (method === "windows" && check === "windowSize-out-of-range");
}

export function exponentExpectation(method, check, present) {
  if (!selected(method, check)) return;
  if (!present) return {
    caught: [["RangeError", "TypeError"]],
    outcome: "Test262Error",
    message: "Expected a RangeError but got a TypeError",
  };
  return {
    caught: Array.from({ length: 5 }, () => ["RangeError", "RangeError"]),
    outcome: "normal",
  };
}

// Call only in the separate assertion-observation realm, after the
// pristine script. Both exponentiations and the composite expression
// are checked with literal operands and again with runtime operands.
export function observeIteratorProposalPowers({ ctx, method, check, label }) {
  if (!selected(method, check)) return;
  const code = `[
    2 ** 32, 2 ** 53, 2 ** 32 - 1,
    ...((x, a, b) => [x ** a, x ** b, x ** a - 1])(2, 32, 53)
  ]`;
  const probe = new Script(code, { filename: "iterator-proposal-powers.js" });
  const result = probe.runInContext(ctx, { timeout: 1000 });
  const wanted = [4294967296, 9007199254740992, 4294967295];
  assert.deepEqual(Array.from(result), [...wanted, ...wanted], label);
}
