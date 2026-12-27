// The same namespace is read before and after a second dynamic import.
// Read the cell through the actual namespace at each assertion. Saving the
// namespace alone would expose only its final value.
import assert from "node:assert/strict";
import { types } from "node:util";
import { setImmediate } from "node:timers/promises";

export const updatePath = "test/language/expressions/dynamic-import/update-to-dynamic-import.js";
export const updateTargets = ["./update-to-dynamic-import_FIXTURE.js", "./update-to-dynamic-import-other_FIXTURE.js"];

export function updateResults(path,requests,modules,evaluations,replies,referrers) {
  assert.equal(path,updatePath);
  assert.deepEqual(requests,updateTargets,path);
  assert.deepEqual([...modules.keys()],updateTargets,path);
  assert.equal(referrers.length,2,path);
  const [provider,consumer] = modules.values();
  assert.equal(referrers[1],provider,path);
  assert.equal(replies.length,2,path);
  assert.equal(evaluations.size,2,path);
  for (const [i,child] of [provider,consumer].entries()) {
    assert.equal(child.status,"evaluated",path);
    assert.ok(evaluations.has(child),path);
    assert.equal(child.moduleRequests.length,0,path);
    assert.ok(types.isModuleNamespaceObject(child.namespace),path);
    assert.deepEqual(Object.getOwnPropertyNames(child.namespace),i ? ["default"] : ["default","x"],path);
    assert.equal(replies[i].name,updateTargets[i],path);
    assert.equal(replies[i].failed,false,path);
    assert.equal(replies[i].result,child.namespace,path);
  }
  assert.notEqual(provider.namespace,consumer.namespace,path);
  assert.equal(provider.namespace.x,"other",path);
  assert.equal(typeof provider.namespace.default,"function",path);
  assert.equal(provider.namespace.default.length,0,path);
  assert.equal(consumer.namespace.default,42,path);
}

export function updateAssertions(ctx,path,{requests,replies}) {
  assert.ok(!("test262Update" in ctx) && Object.isExtensible(ctx),path);
  const done = [], seen = [];
  let callback;
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      done.push([args.length,seen.length]);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const i = seen.length;
      assert.equal(requests.length,i === 0 ? 1 : 2,path);
      assert.equal(replies.length,requests.length,path);
      if (!i) {
        callback = ctx.test262Update;
        assert.equal(typeof callback,"function",path);
        assert.equal(callback.length,1,path);
      }
      assert.equal(ctx.test262Update,callback,path);
      const live = i < 2 ? replies[0].result.x : replies[1].result.default;
      const result = Reflect.apply(fn,self,args);
      assert.equal(args[0],live,path);
      seen.push(live);
      return result;
    },
  });
  const verify = async result => {
    assert.equal(result,undefined,path);
    await setImmediate();
    assert.deepEqual(seen,["first","other",42],path);
    assert.deepEqual(done,[[0,3]],path);
    assert.equal(ctx.test262Update,callback,path);
  };
  verify.returned = () => {
    assert.deepEqual(requests,[updateTargets[0]],path);
    assert.equal(seen.length,0,path);
  };
  return verify;
}
