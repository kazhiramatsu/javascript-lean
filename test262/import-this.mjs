// fn.call passes a primitive. Strict entry preserves it, sloppy entry
// boxes it. Both modes must issue the identical empty-attribute request.
// Do not replace String.prototype.toString to observe the conversion.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";

export const receiverPath = "test/language/expressions/dynamic-import/assignment-expression/this.js";
export const receiverProfile = "asyncDynamicThis";
const target = "./module-code_FIXTURE.js";

export function validateReceiver(row,deps) {
  const { path } = row;
  assert.equal(path,receiverPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  assert.deepEqual(row.features,["dynamic-import"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js"],path);
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),[target],path);
  return { receiver:true,same:2 };
}

export function receiverResults(path,requests,modules,evaluations,replies,referrers) {
  assert.equal(path,receiverPath);
  assert.deepEqual(requests,[target],path);
  assert.equal(referrers.length,1,path);
  assert.ok(referrers[0] instanceof Script,path);
  assert.deepEqual([...modules.keys()],[target],path);
  const child = modules.get(target);
  assert.equal(child.status,"evaluated",path);
  assert.equal(evaluations.size,1,path);
  assert.ok(evaluations.has(child),path);
  assert.deepEqual(child.moduleRequests.map(r => r.specifier),[target],path);
  const [request] = child.moduleRequests;
  assert.equal(request.phase,"evaluation",path);
  assert.deepEqual(Reflect.ownKeys(request.attributes),[],path);
  const ns = child.namespace;
  assert.ok(types.isModuleNamespaceObject(ns),path);
  assert.equal(Object.getPrototypeOf(ns),null,path);
  assert.deepEqual(Object.getOwnPropertyNames(ns),["default","indirect","local1","renamed"],path);
  assert.deepEqual([ns.default,ns.indirect,ns.local1,ns.renamed],[42,"Test262","Test262","TC39"],path);
  assert.equal(replies.length,1,path);
  assert.equal(replies[0].name,target,path);
  assert.equal(replies[0].failed,false,path);
  assert.equal(replies[0].result,ns,path);
  return ns;
}

export function receiverAssertions(ctx,path,{requests,replies}) {
  assert.equal(path,receiverPath);
  const call = ctx.Function.prototype.call;
  const stringify = ctx.String.prototype.toString;
  const done = [], checks = [];
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      done.push([args.length,args[0],checks.length]);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      checks.push([args[0],args[1],requests.length,replies.length]);
      return result;
    },
  });
  const verify = async (result,ns) => {
    assert.ok(types.isPromise(result),path);
    assert.equal(Object.getPrototypeOf(result),ctx.Promise.prototype,path);
    assert.equal(await result,undefined,path);
    await setImmediate();
    assert.equal(ctx.String.prototype.toString,stringify,path);
    assert.deepEqual(checks,[[ns.local1,"Test262",1,1],[ns.default,42,1,1]],path);
    assert.deepEqual(done,[[1,undefined,2]],path);
  };
  verify.returned = () => {
    assert.deepEqual(requests,[target],path);
    assert.deepEqual(replies,[],path);
    assert.deepEqual(checks,[],path);
    assert.deepEqual(done,[],path);
    assert.ok(types.isAsyncFunction(ctx.fn),path);
    assert.equal(ctx.fn.length,0,path);
    assert.equal(Object.getPrototypeOf(Object.getPrototypeOf(ctx.fn)),ctx.Function.prototype,path);
    assert.equal(ctx.fn.call,call,path);
  };
  return verify;
}
