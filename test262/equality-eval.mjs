import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/does-not-equals/S11.9.2_A6.1.js",{"sha256":"44ef1ed02c3594fb94b0dce8b77a1a1e8ae01347008416764e75df4abfcda33b","profile":"equalityEval","kind":"not","probes":0,"dynamic":true}],
  ["test/language/expressions/equals/S11.9.1_A6.1.js",{"sha256":"b4d3049544e92b8e9d13be3f41c8b4fc12556d9878baf526fc2460b62dece32e","profile":"equalityEval","kind":"equal","probes":0,"dynamic":true}],
  ["test/language/expressions/strict-does-not-equals/S11.9.5_A6.1.js",{"sha256":"4cab2b09e539eed4e8b5cb0c3fc88787164c8d9b4e20c4449a6a93fd083b461d","profile":"equalityEval","kind":"strictNot","probes":0,"dynamic":true}],
  ["test/language/expressions/strict-equals/S11.9.4_A6.1.js",{"sha256":"b72596650bd3d7e932fe8524bdb457075d4494f7b649086ba9cd0254aaa27857","profile":"equalityEval","kind":"strict","probes":0,"dynamic":true}],
]);

const profiles = new Map([["equalityEval",{flags:[],modes:["sloppy","strict"]}]]);
export const { permitsEval, verifyEval, requireSource, trace } = pinned(cases,profiles);

function completed(ctx,path,mode) {
  const slot = Object.getOwnPropertyDescriptor(ctx,"x");
  if (mode === "strict") {
    assert.equal(slot,undefined,path);
    assert.equal("x" in ctx,false,path);
  } else {
    assert.deepEqual(slot,{value:undefined,writable:true,enumerable:true,configurable:true},path);
  }
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"undefined"),
    {value:undefined,writable:false,enumerable:false,configurable:false},path);
}

function instrument(ctx,path,mode) {
  const original = ctx.eval, clear = noFailure(ctx,path);
  let reads = 0;
  Object.defineProperty(ctx,"eval",{
    configurable:true,
    get() {
      assert.equal("x" in ctx,false,path);
      reads++;
      return original;
    }
  });
  return result => {
    clear();
    assert.equal(result,undefined,path);
    assert.equal(reads,1,path);
    completed(ctx,path,mode);
  };
}

export const equalityEval = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const {path} = row, original = ctx.eval, clear = noFailure(ctx,path);
  assert.ok(permitsEval(row,spec.profile),path);
  assert.equal("x" in ctx,false,path);
  return result => {
    clear();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,original,path);
    completed(ctx,path,mode);
    trace(row,mode,spec,source,t => instrument(t,path,mode));
  };
});
