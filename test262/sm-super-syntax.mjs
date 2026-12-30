import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallIllegal.js",{"sha256":"fbe7a232c96aed9430a5ffe8bc37e09b37af0ef3fba2575154f2f96ef3f46a3b","kind":"outside","probes":2,"profile":"smSuperSyntax","dynamic":true}],
]);


const gate = pinned(cases, new Map([
  ["smSuperSyntax", { flags: [], modes: ["sloppy", "strict"] }]
]));

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smSuperSyntax") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Leave both intrinsics in place, including the lexical direct eval.
export const smSuperSyntax = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const { path } = row;
  gate.requireSource(row, spec, source);
  const originalFunction = ctx.Function, originalEval = ctx.eval;
  const callbacks = new Set();
  const caught = observeClassThrows(ctx, path, [ctx.SyntaxError, ctx.SyntaxError], (fn, i) => {
    assert.equal(ctx.Function, originalFunction, path);
    assert.equal(ctx.eval, originalEval, path);
    assert.equal(fn.length, 0, path);
    assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    assert.equal(Object.getPrototypeOf(fn), originalFunction.prototype, path);
    assert.equal(callbacks.size, i, path);
    assert.ok(!callbacks.has(fn), path);
    callbacks.add(fn);
  });
  return result => {
    caught();
    assert.equal(callbacks.size, spec.probes, path);
    assert.equal(ctx.Function, originalFunction, path);
    assert.equal(ctx.eval, originalEval, path);
    assert.equal(result, undefined, path);
  };
});
