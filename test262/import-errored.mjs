// Failed evaluation is persistent. A later request reaches the same
// module record and rejects a fresh import promise with the original error.
import assert from "node:assert/strict";
import { types } from "node:util";
import { setImmediate } from "node:timers/promises";

export const errorPath = "test/language/expressions/dynamic-import/import-errored-module.js";
export const errorTarget = "./import-errored-module_FIXTURE.js";

export function cachedFailure(path,requests,modules,evaluations,replies) {
  assert.equal(path,errorPath);
  assert.deepEqual(requests,[errorTarget,errorTarget],path);
  assert.deepEqual([...modules.keys()],[errorTarget],path);
  const record = modules.get(errorTarget);
  assert.equal(record.moduleRequests.length,0,path);
  assert.equal(record.status,"errored",path);
  assert.equal(evaluations.size,1,path);
  assert.ok(evaluations.has(record),path);
  assert.equal(replies.length,2,path);
  for (const r of replies) {
    assert.equal(r.name,errorTarget,path);
    assert.equal(r.failed,true,path);
    assert.equal(r.result,record.error,path);
  }
  return record.error;
}

export function rejectionAssertions(ctx,test) {
  const { path } = test;
  const imports = [], helpers = [];
  const C = ctx.Promise, ErrorClass = ctx.Error;
  ctx.assert.throwsAsync = new Proxy(ctx.assert.throwsAsync,{
    apply(fn,self,[ctor,f,...rest]) {
      assert.equal(ctor,ErrorClass,path);
      const observed = new Proxy(f,{
        apply(callback,receiver,args) {
          const value = Reflect.apply(callback,receiver,args);
          assert.ok(types.isPromise(value) && value instanceof C,path);
          imports.push(value);
          return value;
        },
      });
      const result = Reflect.apply(fn,self,[ctor,observed,...rest]);
      assert.ok(types.isPromise(result) && result instanceof C,path);
      helpers.push(result);
      return result;
    },
  });
  return async (result,reason) => {
    assert.equal(result,undefined,path);
    assert.ok(reason instanceof ErrorClass && reason.constructor === ErrorClass,path);
    assert.equal(reason.message,"boom",path);
    assert.equal(imports.length,2,path);
    assert.equal(helpers.length,2,path);
    assert.equal(new Set([...imports,...helpers]).size,4,path);
    for (const p of helpers) assert.equal(await p,undefined,path);
    for (const p of imports) await assert.rejects(p,error => error === reason,path);
    await setImmediate();
  };
}
