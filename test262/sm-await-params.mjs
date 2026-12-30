import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/await-in-parameters-of-async-func.js",{"sha256":"3be3bd5e89b8eba3a635394bb52053e24ce5f831f42c8edaa24b5367cbe93ab8","kind":"params","probes":16,"profile":"smAwaitParams","dynamic":true,"throws":11,"normal":5}],
]);

const permitted=pinned(cases,new Map([["smAwaitParams",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smAwaitParams") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

function check(ctx,path) {
  const evaluator=ctx.eval;
  const hidden=["code","a","f","testNoException","testAwaitInDefaultExprOfAsyncFunc"];
  for (const name of [...hidden,"test"]) assert.equal(name in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    for (const name of hidden) assert.equal(name in ctx,false,path);
    assert.equal(ctx.eval,evaluator,path);
    assert.equal(typeof ctx.test,"function",path);
    assert.equal(ctx.test.name,"test",path);
    assert.equal(ctx.test.length,0,path);
    bindings(ctx,path,["test"],new Map([["test",ctx.test]]));
  };
}

export const smAwaitParams=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  assert.equal(spec.normal+spec.throws,spec.probes,row.path);
  const finish=check(ctx,row.path);
  return result=>{
    finish(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const done=check(fresh,row.path);
      const labels=Array(spec.throws).fill("await expression can't be used in parameter");
      const verify=traceSyntaxErrors(fresh,row.path,labels);
      return answer=>{done(answer);verify();};
    });
  };
});
