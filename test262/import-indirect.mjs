// A Script imports a module whose default export is a second import
// promise. The host can settle these requests in either order.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";
import { setImmediate } from "node:timers/promises";

export const evalPath = "test/language/expressions/dynamic-import/usage-from-eval.js";
export const evalTarget = "./module-code_FIXTURE.js";
export const indirectPath = "test/language/expressions/dynamic-import/indirect-resolution.js";
export const indirectTargets = ["./indirect-resolution-1_FIXTURE.js","./indirect-resolution-2_FIXTURE.js"];

export function indirectLoad(path,requests,modules,evaluations,replies,referrers) {
  assert.equal(path,indirectPath);
  assert.deepEqual(requests,indirectTargets,path);
  assert.deepEqual([...modules.keys()],indirectTargets,path);
  assert.equal(referrers.length,2,path);
  const [outer,leaf] = modules.values();
  assert.equal(referrers[1],outer,path);
  assert.equal(evaluations.size,2,path);
  assert.equal(replies.length,2,path);
  for (const [name,child] of modules) {
    assert.equal(child.status,"evaluated",path);
    assert.ok(evaluations.has(child),path);
    assert.equal(child.moduleRequests.length,0,path);
    assert.deepEqual(Object.getOwnPropertyNames(child.namespace),["default"],path);
    const sent = replies.filter(r => r.name === name);
    assert.equal(sent.length,1,path);
    assert.equal(sent[0].failed,false,path);
    assert.equal(sent[0].result,child.namespace,path);
  }
  assert.notEqual(outer.namespace,leaf.namespace,path);
  assert.equal(leaf.namespace.default,42,path);
  return { imported:outer.namespace.default, target:leaf.namespace };
}

// The single static re-export must return to the loaded module.
export function evaluatedLoad(path,requests,modules,evaluations,replies) {
  assert.equal(path,evalPath);
  assert.deepEqual(requests,[evalTarget],path);
  assert.deepEqual([...modules.keys()],[evalTarget],path);
  const mod = modules.get(evalTarget);
  assert.equal(mod.status,"evaluated",path);
  assert.equal(evaluations.size,1,path);
  assert.ok(evaluations.has(mod),path);
  assert.deepEqual(mod.moduleRequests.map(r => r.specifier),[evalTarget],path);
  assert.equal(replies.length,1,path);
  assert.equal(replies[0].name,evalTarget,path);
  assert.equal(replies[0].failed,false,path);
  assert.equal(replies[0].result,mod.namespace,path);
  const target = mod.namespace;
  assert.deepEqual(Object.getOwnPropertyNames(target),["default","indirect","local1","renamed"],path);
  assert.deepEqual([target.default,target.indirect,target.local1,target.renamed],
    [42,"Test262","Test262","TC39"],path);
  return { target };
}

export function indirectAssertions(ctx,test) {
  const { path } = test, done = [], seen = [];
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      done.push(Array.from(args));
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      const answer = Reflect.apply(fn,self,args);
      seen.push(args[0]);
      return answer;
    },
  });
  const verify = async (result,{imported,target}) => {
    if (test.stream.directEval) imported = new Script("p").runInContext(ctx,{timeout:1000});
    for (const p of [result,imported]) {
      assert.ok(types.isPromise(p),path);
      assert.equal(Object.getPrototypeOf(p),ctx.Promise.prototype,path);
    }
    assert.notEqual(result,imported,path);
    assert.equal(await imported,target,path);
    assert.equal(await result,undefined,path);
    await setImmediate();
    assert.deepEqual(done,[[undefined]],path);
    const expected = test.stream.directEval ? [imported,ctx.Promise.prototype,42,"Test262","TC39","Test262"]
      : [imported,ctx.Promise.prototype,ctx.Promise,42];
    assert.equal(seen.length,expected.length,path);
    for (const [i,value] of expected.entries()) assert.equal(seen[i],value,path);
  };
  verify.returned = () => {
    assert.equal(seen.length,test.stream.directEval ? 2 : 0,path);
    assert.equal(done.length,0,path);
  };
  return verify;
}
