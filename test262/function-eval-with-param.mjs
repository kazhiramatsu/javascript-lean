import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const path = "test/staging/sm/Function/implicit-this-in-parameter-expression.js";
const profile = "functionEvalWithParam";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"5b9008b32fe6fdbfc81334134c0ab38488965438d5d872586b5121b6e6a4ad65"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:["noStrict"], modes:["sloppy"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// Check the exact no-substitution template. Keep intrinsic direct eval.
export const functionEvalWithParam = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  assert.equal(mode,"sloppy",path);
  const parts = source.split("`");
  assert.equal(parts.length,3,path);
  assert.equal(parts[1].length,136,path);
  assert.equal(sha256(parts[1]),"4e5ac214e992e48056900cd01beb1c1c89cf1ba791c33ae268bd2dec527bb05d",path);
  const evaluate = ctx.eval;
  for (const key of ["f","a","g"]) assert.equal(key in ctx,false,path);
  const finish = sameChecks(ctx,path,[[undefined,undefined]]);
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evaluate,path);
    assert.equal(typeof ctx.f,"function",path);
    assert.equal(ctx.f.length,0,path);
    for (const key of ["a","g"]) assert.equal(key in ctx,false,path);
  };
});
