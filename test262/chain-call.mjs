import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/call-expression.js",{"sha256":"fc1eca21ad14c895607e7e47dfa898d8e0f747f338f177136d092f8cc069051a","kind":"calls","probes":11}],
]);


const declarations = ["fn","fn2","fn3","fn4","fn5","fn6","fn7"];
const names = [...declarations,"obj","A","B"];
const read = new Script("[obj,A,B]");
const values = [33,undefined,44,undefined,66,undefined,77,undefined,88,undefined,undefined];
function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const object = ctx.Object.prototype;
  const func = ctx.Function.prototype;
  for (const x of names) assert.equal(x in ctx,false,path);
  assert.equal(values.length,spec.probes,path);
  const compared = sameChecks(ctx,path,values.map(x => [x,x]));
  const clean = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    compared();
    bindings(ctx,path,names,new Map(declarations.map(x => [x,ctx[x]])));
    const [obj,A,B] = read.runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(obj),object,path);
    expectData(path,obj,"fn",obj.fn,true,true,true);
    const methods = [...declarations.map(x => [ctx[x],x]),[obj.fn,"fn"],[A,"A"],[B,"B"]];
    assert.equal(new Set(methods.map(([f]) => f)).size,methods.length,path);
    for (const [f,name] of methods) {
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),f === B ? A : func,path);
      expectData(path,f,"name",name,false,false,true);
      expectData(path,f,"length",0,false,false,true);
      if (f === obj.fn) {
        assert.equal(Object.hasOwn(f,"prototype"),false,path);
      } else {
        expectData(path,f,"prototype",f.prototype,f !== A && f !== B,false,false);
        assert.equal(Object.getPrototypeOf(f.prototype),f === B ? A.prototype : object,path);
        expectData(path,f.prototype,"constructor",f,true,false,true);
      }
    }
  };
}

export const chainCall = makeObserver(cases,monitor);
