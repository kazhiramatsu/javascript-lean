import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/geterNoExprClosure.js",{"sha256":"8f70bcff431f35c77f1af3552f4d34cbcfe555f652ec49aab9d3c74bdac11726","kind":"accessor","probes":2,"profile":"smClassAccessorSyntax","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smClassAccessorSyntax", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassAccessorSyntax") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

export const smClassAccessorSyntax = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const { path } = row;
  const seen = new Set();
  const finish = observeClassThrows(ctx,path,Array(spec.probes).fill(ctx.SyntaxError),(callback,i) => {
    assert.equal(callback.length,0,path);
    assert.equal(callback.name,"",path);
    assert.ok(!Object.hasOwn(callback,"prototype"),path);
    assert.equal(Object.getPrototypeOf(callback),ctx.Function.prototype,path);
    assert.ok(!seen.has(callback),path);
    seen.add(callback);
    assert.equal(seen.size,i+1,path);
  });
  // Preserve direct eval and both source strings in the original realm.
  return output => {
    finish();
    assert.equal(output,undefined,path);
    assert.equal(seen.size,2,path);
    assert.equal(Object.hasOwn(ctx,"foo"),false,path);
  };
});
