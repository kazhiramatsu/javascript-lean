import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/language/statements/for-in/nonstrict-initializer.js",{"sha256":"ad6fa912dfd2187e8b4cc015781e4ec30b5d8e09d53f269f6aab2775851c686f","probes":6}],
]);


const slots = ["effects","stored","a","iterations"];
const comparisons = [
  [1,1],
  [0,0],
  [0,0],
  [-1,-1,"Initialized value should be available to RHS"],
  [1,1,"Initializer should only be executed once"],
  [3,3,"Loop body should be executed the appropriate number of times"],
];

export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.equal(spec.probes,comparisons.length,path);
  const clean = noFailure(ctx,path);
  const checked = sameChecks(ctx,path,comparisons);
  bindings(ctx,path,slots,new Map());
  return result => {
    clean();
    checked();
    assert.equal(result,undefined,path);
    bindings(ctx,path,slots,new Map());
  };
});
