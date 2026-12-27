// External evidence only. The proof reconstructs its program from the raw Script.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const prefix = "test/built-ins/AsyncGeneratorPrototype/";
const plans = {
  "next/iterator-result-prototype.js": ["truth","truth","prototype"],
  "next/return-promise.js": ["truth"],
  "return/iterator-result-prototype.js": ["truth","truth","prototype"],
  "return/request-queue-order-state-executing.js": [1,1,false,"truth",2,42,true,3,"undefined",true],
  "return/return-promise.js": ["truth"],
  "throw/request-queue-order-state-executing.js": [1,1,false,3,"reason",true],
  "throw/return-rejected-promise.js": ["truth"],
};
const timeout = { timeout: 1000 };
const pristine = new Script("({ obj: Object.prototype, promise: Promise.prototype, error: Error.prototype })");
const outcome = new Script(`(() => {
  const events = [];
  result.then(v => { events.push("fulfilled",v); }, e => { events.push("rejected",e); });
  return events;
})()`, {filename:"generator-promise-outcome.js"});

function planFor(path, asyncFlag) {
  assert.ok(path.startsWith(prefix), path);
  const key = path.slice(prefix.length);
  assert.ok(Object.hasOwn(plans,key),path);
  assert.equal(asyncFlag, !key.endsWith("/return-promise.js"),path);
  return plans[key];
}

export function reentryMetadata(row, asyncFlag) {
  planFor(row.path,asyncFlag);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,asyncFlag ? ["async"] : [],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,asyncFlag ? ["assert.js","sta.js","doneprintHandle.js"] :
    ["assert.js","sta.js"],row.path);
  assert.ok(row.features.includes("async-iteration"),row.path);
}

export function monitorReentry(ctx, path, asyncFlag) {
  const plan = planFor(path,asyncFlag);
  const { obj,promise,error } = pristine.runInContext(ctx,timeout);
  const calls = [];
  const returning = path.endsWith("/return/request-queue-order-state-executing.js");
  const throwing = path.endsWith("/throw/request-queue-order-state-executing.js");
  const message = path.endsWith("/throw/return-rejected-promise.js");
  function trace(target,key) {
    const fn = target[key];
    assert.equal(typeof fn,"function",path);
    target[key] = new Proxy(fn,{
      apply(f,receiver,args) {
        const value = Reflect.apply(f,receiver,args);
        calls.push({key,args,value,order:ctx.order,caught:ctx.caughtErr,
          execution:ctx.executionorder,set:ctx.valueisset});
        return value;
      }
    });
  }
  function native(p) {
    assert.ok(types.isPromise(p),path);
    assert.equal(Object.getPrototypeOf(p),promise,path);
  }
  trace(ctx.assert,"sameValue");
  trace(ctx,"assert");
  if (asyncFlag) trace(ctx,"$DONE");

  return result => {
    assert.equal(calls.length,plan.length + Number(asyncFlag),path);
    const values = { prototype:obj,reason:ctx.thrownErr,undefined:undefined };
    for (const [i,expect] of plan.entries()) {
      const c = calls[i];
      assert.equal(c.value,undefined,path);
      if (expect === "truth") {
        assert.equal(c.key,"assert",path);
        assert.equal(c.args[0],true,path);
      } else {
        assert.equal(c.key,"sameValue",path);
        assert.ok(c.args.length >= 2,path);
        const v = typeof expect === "string" ? values[expect] : expect;
        assert.equal(c.args[0],v,path);
        assert.equal(c.args[1],v,path);
      }
    }
    if (returning) {
      assert.deepEqual(calls.map(c => c.execution),[1,1,1,1,2,2,2,3,3,3,3],path);
      assert.ok(calls.every(c => c.set === true),path);
      assert.equal(ctx.executionorder,3,path);
      assert.equal(ctx.valueisset,true,path);
    }
    if (throwing) {
      assert.equal(Object.getPrototypeOf(ctx.thrownErr),error,path);
      assert.deepEqual(calls.map(c => c.order),[1,1,1,3,3,3,3],path);
      for (const [i,c] of calls.entries()) {
        assert.equal(c.caught,i < 3 ? undefined : ctx.thrownErr,path);
      }
      assert.equal(ctx.order,3,path);
      assert.equal(ctx.caughtErr,ctx.thrownErr,path);
    }
    if (asyncFlag) {
      native(result);
      const done = calls.at(-1);
      assert.equal(done.key,"$DONE",path);
      assert.equal(done.args.length,1,path);
      assert.equal(done.args[0],undefined,path);
    } else {
      assert.equal(result,undefined,path);
    }
    // The only global "result" promises are the two synchronous scripts
    // and the rejection case. Observe them after the original checkpoint.
    if (!asyncFlag || message) {
      native(ctx.result);
      const events = outcome.runInContext(ctx,timeout);
      assert.equal(events.length,2,path);
      assert.equal(events[0],message ? "rejected" : "fulfilled",path);
      const item = events[1];
      if (message) {
        assert.equal(Object.getPrototypeOf(item),ctx.Test262Error.prototype,path);
        assert.equal(ctx.errormessage,"Promise rejected.",path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(item,"message"),{
          value:ctx.errormessage,writable:true,enumerable:true,configurable:true
        },path);
      } else {
        assert.equal(Object.getPrototypeOf(item),obj,path);
        assert.deepEqual(Reflect.ownKeys(item),["value","done"],path);
        assert.equal(item.value,undefined,path);
        assert.equal(item.done,true,path);
      }
    }
  };
}
