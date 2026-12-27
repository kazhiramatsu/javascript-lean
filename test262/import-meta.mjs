// The metadata object is created by the VM with the default host hooks.
// Observe its use inside the caller. Never supply an import.meta initializer
// or a fallback dependency in order to make the conditional succeed.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";

export const metaPath = "test/language/expressions/dynamic-import/assignment-expression/import-meta.js";
export const metaProfile = "moduleAsyncDynamicMeta";

export function validateMeta(row,deps) {
  const { path } = row;
  assert.equal(path,metaPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["module","async"],["module"]],path);
  assert.deepEqual(row.features,["dynamic-import","import.meta"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  if (deps !== undefined) assert.deepEqual(deps,[],path);
}

export function metaResults(path,main,requests,opened,modules,evaluations) {
  assert.equal(path,metaPath);
  assert.equal(main,"./import-meta.js",path);
  assert.deepEqual(requests,[],path);
  assert.equal(opened.size,0,path);
  assert.deepEqual([...modules.keys()],[main],path);
  const mod = modules.get(main);
  assert.equal(mod.status,"evaluated",path);
  assert.equal(mod.moduleRequests.length,0,path);
  assert.equal(evaluations.size,1,path);
  assert.ok(evaluations.has(mod),path);
  assert.ok(types.isModuleNamespaceObject(mod.namespace),path);
  assert.deepEqual(Object.getOwnPropertyNames(mod.namespace),[],path);
}

export function metaAssertions(ctx,path) {
  assert.equal(path,metaPath);
  const C = ctx.Promise, E = ctx.TypeError;
  const prototype = ctx.Object.prototype;
  const key = "hasOwnProperty";
  const descriptor = Object.getOwnPropertyDescriptor(prototype,key);
  const order = [], comparisons = [], guards = [], notices = [];
  // Retain the native own-property test, its receiver, argument list and
  // return value. This is the only use of that method in the admitted code.
  Object.defineProperty(prototype,key,{ ...descriptor,value:new Proxy(descriptor.value,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      guards.push([self,args.length,args[0],result]);
      order.push("own");
      return result;
    },
  }) });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      comparisons.push([args[0],args[1]]);
      order.push("same");
      return result;
    },
  });
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      notices.push([args.length,args[0]]);
      order.push("done");
      return Reflect.apply(fn,self,args);
    },
  });
  return async () => {
    // Run after completionMonitor. Wait for the source's own handlers
    // before attaching an independent observer to its rejected promise.
    await setImmediate();
    Object.defineProperty(prototype,key,descriptor);
    assert.deepEqual(order,["same","own","own","own","same","done"],path);
    assert.deepEqual(notices,[[1,undefined]],path);
    const [[resolved,p],[actual,expected]] = comparisons;
    assert.ok(types.isPromise(p),path);
    assert.equal(Object.getPrototypeOf(p),C.prototype,path);
    assert.equal(resolved,p,path);
    assert.equal(actual,E,path);
    assert.equal(expected,E,path);
    const [[obj]] = guards;
    assert.equal(Object.getPrototypeOf(obj),null,path);
    assert.deepEqual(Reflect.ownKeys(obj),[],path);
    const required = ["toString","valueOf",ctx.Symbol.toPrimitive];
    for (const [i,[receiver,n,k,result]] of guards.entries()) {
      assert.equal(receiver,obj,path);
      assert.equal(n,1,path);
      assert.equal(k,required[i],path);
      assert.equal(result,false,path);
    }
    await assert.rejects(p,err => types.isNativeError(err) &&
      Object.getPrototypeOf(err) === E.prototype && err.constructor === actual,path);
  };
}
