import assert from "node:assert/strict";
import { createHash } from "node:crypto";

export const fromAsyncRoot = "test/built-ins/Array/fromAsync/";

export function pinnedAsync(row,source,expected,includes,features = ["Array.fromAsync"]) {
  const path = row.path;
  assert.equal(row.sha256,expected,path);
  if (source !== undefined) {
    assert.equal(typeof source,"string",path);
    assert.equal(createHash("sha256").update(source).digest("hex"),expected,path);
  }
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],features,includes,
      ["assert.js","sta.js","doneprintHandle.js",...includes]],path);
}
