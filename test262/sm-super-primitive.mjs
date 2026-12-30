import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superThisStrictNoBoxing.js",{"sha256":"19c580166c00ad992465a5d572aeefa013ffabffc55bc1a874cbb61c5e3ab625","kind":"both","probes":12,"profile":"smSuperPrimitive"}],
]);

export const smSuperPrimitive = makeObserver(cases,(ctx,{path},mode,spec) => {
  const inputs = [], methods = [], outputs = [];
  const functions = ctx.Function.prototype;
  const original = functions.call;
  functions.call = new Proxy(original,{apply(fn,self,args) {
    if (typeof self !== "function" ||
        (self.name !== "super_prop" && self.name !== "super_elem"))
      return Reflect.apply(fn,self,args);
    assert.equal(args.length,1,path);
    assert.equal(inputs.length,outputs.length,path);
    methods.push(self);
    inputs.push(args[0]);
    const value = Reflect.apply(fn,self,args);
    assert.equal(value,args[0],path);
    return value;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(inputs.length,outputs.length+1,path);
    assert.equal(args[0],inputs[outputs.length],path);
    assert.equal(args[1],args[0],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    outputs.push(args[0]);
    return result;
  }});
  return result => {
    functions.call = original;
    assert.equal(result,undefined,path);
    assert.equal(outputs.length,spec.probes,path);
    assert.equal(inputs.length,spec.probes,path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    const C = get("C"), D = get("D");
    assert.equal(Object.getPrototypeOf(D),C,path);
    assert.equal(Object.getPrototypeOf(D.prototype),C.prototype,path);
    const a = Object.getOwnPropertyDescriptor(C.prototype,"prop_this");
    assert.equal(a.get.name,"get prop_this",path);
    assert.equal(a.get.length,0,path);
    assert.equal(a.set,undefined,path);
    assert.equal(a.enumerable,false,path);
    assert.equal(a.configurable,true,path);
    assert.equal(ctx.g_prop_this,"prop_this",path);
    assert.equal(typeof ctx.barsym,"symbol",path);
    assert.equal(ctx.barsym.description,"bar",path);
    assert.equal(Symbol.keyFor(ctx.barsym),undefined,path);
    const expected = [3,"foo",true,ctx.barsym,null,undefined];
    for (let i = 0; i < outputs.length; i++) {
      assert.equal(outputs[i],expected[i % 6],path);
      assert.equal(methods[i],i < 6 ? D.prototype.super_prop : D.prototype.super_elem,path);
    }
  };
});
