// The pinned VM did not produce an observation for this graph. Bind
// every source in role order without evaluating the modules in Node.
import assert from "node:assert/strict";

const stem = "import-fulfilled-member-of-errored-cycle";
export const cyclePath = "test/language/expressions/dynamic-import/" + stem + ".js";
export const cycleProfile = "asyncDynamicCycle";
// This order gives the five fields of DynamicCycle.Files in the certificate.
export const cycleTargets = Object.freeze(["main","b","c","a","x"].map(x => "./" + stem + "-" + x + "_FIXTURE.js"));
export function validateCycle(row,deps) {
  const { path } = row;
  assert.equal(path,cyclePath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  assert.deepEqual(row.features,["top-level-await","dynamic-import"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],path);
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),cycleTargets,path);
}
