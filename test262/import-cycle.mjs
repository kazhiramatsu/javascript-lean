// An async module member finishes successfully, then the root of its
// component fails. The second import must consult the root. Both catches
// must observe the very same Error that escaped from B.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";
import { types } from "node:util";
import { Script } from "node:vm";

const stem = "import-fulfilled-member-of-errored-cycle";
export const cyclePath = "test/language/expressions/dynamic-import/" + stem + ".js";
export const cycleProfile = "asyncDynamicCycle";
// This order gives the five fields of DynamicCycle.Files in the certificate.
export const cycleTargets = Object.freeze(["main","b","c","a","x"].map(x => "./" + stem + "-" + x + "_FIXTURE.js"));
const [main,b,c,a,x] = cycleTargets;
const edges = new Map([[main,[b,x]],[b,[c]],[c,[a]],[a,[b]],[x,[a]]]);
const message = "async error in B";

export function validateCycle(row,deps) {
  const { path } = row;
  assert.equal(path,cyclePath);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["async"],["sloppy","strict"]],path);
  assert.deepEqual(row.features,["top-level-await","dynamic-import"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],path);
  if (deps !== undefined) assert.deepEqual(deps.map(d => d.specifier),cycleTargets,path);
  // completionMonitor counts both sameValue and notSameValue.
  return { cycle:true,helper:"asyncHelpers.js",same:5 };
}

export function cycleResults(path,requests,modules,evaluations,replies,referrers) {
  assert.equal(path,cyclePath);
  assert.deepEqual(requests,[main,c],path);
  assert.equal(referrers.length,2,path);
  assert.ok(referrers[0] instanceof Script,path);
  assert.equal(referrers[1],referrers[0],path);
  assert.deepEqual([...modules.keys()].sort(),cycleTargets.toSorted(),path);
  assert.equal(new Set(modules.values()).size,5,path);
  // Only dynamic entries get a host evaluate call. Static dependencies
  // participate in the first call through the ordinary VM linker.
  assert.equal(evaluations.size,2,path);
  for (const key of requests) assert.ok(evaluations.has(modules.get(key)),path);
  const root = modules.get(b);
  assert.equal(root.status,"errored",path);
  const reason = root.error;
  assert.ok(types.isNativeError(reason),path);
  assert.equal(reason.message,message,path);
  for (const [name,target] of edges) {
    const mod = modules.get(name);
    assert.equal(mod.identifier,name,path);
    assert.deepEqual(mod.moduleRequests.map(r => r.specifier),target,path);
    for (const request of mod.moduleRequests) {
      assert.equal(request.phase,"evaluation",path);
      assert.deepEqual(Reflect.ownKeys(request.attributes),[],path);
    }
    if (name === a || name === c) {
      assert.equal(mod.status,"evaluated",path);
      assert.ok(types.isModuleNamespaceObject(mod.namespace),path);
      assert.deepEqual(Object.getOwnPropertyNames(mod.namespace),[],path);
    } else {
      assert.equal(mod.status,"errored",path);
      assert.equal(mod.error,reason,path);
    }
  }
  assert.equal(replies.length,2,path);
  for (const [i,reply] of replies.entries()) {
    assert.equal(reply.name,requests[i],path);
    assert.equal(reply.failed,true,path);
    assert.equal(reply.result,reason,path);
  }
  return reason;
}

export function cycleAssertions(ctx,path,{requests,replies}) {
  assert.equal(path,cyclePath);
  const ErrorClass = ctx.Error;
  const checks = [], done = [];
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      done.push([args.length,checks.length]);
      return Reflect.apply(fn,self,args);
    },
  });
  for (const key of ["notSameValue","sameValue"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key],{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        checks.push([key,args[0],args[1],requests.length,replies.length]);
        return result;
      },
    });
  }
  const verify = async (result,reason) => {
    assert.equal(result,undefined,path);
    await setImmediate();
    assert.ok(reason instanceof ErrorClass,path);
    assert.equal(Object.getPrototypeOf(reason),ErrorClass.prototype,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(reason,"message"),
      {value:message,writable:true,enumerable:false,configurable:true},path);
    assert.deepEqual(done,[[0,5]],path);
    const expected = [
      ["notSameValue",reason,null,1],
      ["sameValue",true,true,1],
      ["sameValue",message,message,1],
      ["notSameValue",reason,null,2],
      ["sameValue",reason,reason,2],
    ];
    assert.equal(checks.length,expected.length,path);
    for (const [i,[method,actual,target,count]] of expected.entries()) {
      const [key,left,right,issued,settled] = checks[i];
      assert.equal(key,method,path);
      // A new Error with the same message and stack is not interchangeable.
      assert.equal(left,actual,path);
      assert.equal(right,target,path);
      assert.equal(issued,count,path);
      assert.equal(settled,count,path);
    }
  };
  verify.returned = () => {
    assert.deepEqual(requests,[main],path);
    assert.deepEqual(replies,[],path);
    assert.deepEqual(checks,[],path);
    assert.deepEqual(done,[],path);
  };
  return verify;
}
