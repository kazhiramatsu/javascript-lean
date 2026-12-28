import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/template-literal/division-after-no-substitution-template.js",{"sha256":"f295a7b0427367937922caf80d326bae4901074d5d7041c4e7b0db5f7e83c616","kind":"division","probes":6,"profile":"templateSteps"}],
  ["test/language/expressions/template-literal/evaluation-order.js",{"sha256":"f5296b3d57f807242feaf42cca5b4a09440a92d83abd01d7fe169cdc194b5d0d","kind":"order","probes":5,"profile":"templateSteps"}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(row.includes.length,0,path);
  const order = spec.kind === "order";
  const clean = noFailure(ctx,path);
  const checks = order ?
    [["a0b1c2d","a0b1c2d"],[0,0],[1,1],[2,2],[1,1]] :
    [[4,4,"`8` / 2"],[2,2,"`8` /2/ 2"],[4,4,"(`8` / 2)"],
     [7,7,"[`8` / 2, `9` / 3]"],[NaN,NaN,"(`t` / 2)"],[4,4,"`8` <LF> / 2"]];
  assert.equal(checks.length,spec.probes,path);
  const finish = sameChecks(ctx,path,checks);
  const refs = ["a","b","c","d","e","f"];
  const names = ["tag","i","callCount",...refs];
  for (const name of names) assert.ok(!(name in ctx),path);
  const arrayProto = ctx.Array.prototype, functionProto = ctx.Function.prototype;
  let array, tag;
  function snapshot(k) {
    if (order) {
      if (k === 0) tag = ctx.tag;
      assert.equal(typeof tag,"function",path);
      assert.equal(Object.getPrototypeOf(tag),functionProto,path);
      expectData(path,tag,"name","tag",false,false,true);
      expectData(path,tag,"length",4,false,false,true);
      bindings(ctx,path,names,new Map([["tag",tag],["i",3],["callCount",k===0?undefined:1]]));
    } else {
      if (k === 3) array = ctx.d;
      if (k >= 3) {
        assert.ok(Array.isArray(array),path);
        assert.equal(Object.getPrototypeOf(array),arrayProto,path);
        expectData(path,array,"length",2,true,false,false);
        expectData(path,array,"0",4,true,true,true);
        expectData(path,array,"1",3,true,true,true);
      }
      const values = [4,2,4,array,NaN,4];
      bindings(ctx,path,names,new Map(refs.map((x,i)=>[x,i<=k?values[i]:undefined])));
    }
  }
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    snapshot(seen);
    const result = Reflect.apply(fn,self,args);
    snapshot(seen++);
    return result;
  }});
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(seen,spec.probes,path);
    finish();
    clean();
    snapshot(seen);
  };
}

export const templateSteps = makeObserver(cases,monitor);
