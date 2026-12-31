import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropDestructuring.js",{"sha256":"12408173938a4ed50a0302d2b35d4fd38bea584dd40d9b51d785064bdad733ed","kind":"both","probes":4,"profile":"smSuperPattern"}],
]);

const expected = [525600,"Fred"];

function pair(ctx,path,x) {
  assert.equal(Object.getPrototypeOf(x),ctx.Array.prototype,path);
  assert.equal(x.length,2,path);
  assert.equal(x[0],expected[0],path);
  assert.equal(x[1],expected[1],path);
}

// All hooks live in the authenticated, single-use Script realm. Keep
// native iterator identity. The own getter returns the original absence.
export const smSuperPattern = makeObserver(cases,(ctx,{path},mode,spec) => {
  const events = [], inputs = [], logs = [], iters = [], results = [];
  const arrays = ctx.Array.prototype;
  const getIt = arrays[Symbol.iterator];
  let n = 0;
  arrays[Symbol.iterator] = new Proxy(getIt,{apply(fn,receiver,args) {
    assert.equal(args.length,0,path);
    pair(ctx,path,receiver);
    inputs.push(receiver);
    const it = Reflect.apply(fn,receiver,args);
    iters.push(it);
    assert.equal("return" in it,false,path);
    it.next = new Proxy(it.next,{apply(next,self,params) {
      assert.equal(params.length,0,path);
      assert.equal(self,it,path);
      const res = Reflect.apply(next,self,params);
      assert.equal(res.done,false,path);
      assert.equal(res.value,expected[n % 2],path);
      results.push(res);
      events.push("next");
      return res;
    }});
    Object.defineProperty(it,"return",{configurable:true,get() {
      assert.equal(this,it,path);
      events.push("close");
      return undefined;
    }});
    events.push("open");
    return it;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[n % 2],path);
    assert.equal(args[1],args[0],path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    events.push("same");
    return result;
  }});
  arrays.push = new Proxy(arrays.push,{apply(fn,self,args) {
    const i = n % 2;
    assert.equal(self.length,i,path);
    assert.equal(Object.getPrototypeOf(self),arrays,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],expected[i],path);
    if (i === 0) logs.push(self);
    assert.equal(self,logs[logs.length-1],path);
    const count = Reflect.apply(fn,self,args);
    assert.equal(count,i+1,path);
    assert.equal(self[i],expected[i],path);
    events.push("push");
    n++;
    return count;
  }});
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],logs[logs.length-1],path);
    assert.equal(args[1],inputs[inputs.length-1],path);
    pair(ctx,path,args[0]);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    events.push("compare");
    return result;
  }});
  return result => {
    assert.equal(result,undefined,path);
    const one = ["open","next","same","push","next","same","push","close","compare"];
    assert.deepEqual(events,one.concat(one),path);
    assert.equal(n,spec.probes,path);
    assert.equal(new Set(results).size,n,path);
    assert.notEqual(iters[0],iters[1],path);
    assert.equal(inputs[0],inputs[1],path);
    assert.equal(new Set([inputs[0],...logs]).size,3,path);
    const lookup = name => new Script(name).runInContext(ctx,{timeout:1000});
    const d = lookup("d"), base = lookup("base"), derived = lookup("derived");
    assert.equal(Object.getPrototypeOf(d),derived.prototype,path);
    assert.equal(Object.getPrototypeOf(derived.prototype),base.prototype,path);
    assert.equal(Object.getPrototypeOf(derived),base,path);
    assert.equal(Reflect.ownKeys(d).length,0,path);
    assert.equal(lookup("seenValues"),logs[1],path);
    assert.equal(lookup("testArr"),inputs[0],path);
    for (const x of [inputs[0],...logs]) pair(ctx,path,x);
    for (const name of ["minutes","intendent"]) {
      const prop = Object.getOwnPropertyDescriptor(base.prototype,name);
      assert.equal(prop.enumerable,false,path);
      assert.equal(prop.configurable,false,path);
      assert.equal(prop.get,undefined,path);
      assert.equal(prop.set.name,"set",path);
      assert.equal(prop.set.length,1,path);
      assert.equal(Object.hasOwn(derived.prototype,name),false,path);
    }
  };
});
