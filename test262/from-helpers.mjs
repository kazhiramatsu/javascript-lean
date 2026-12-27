// Compare an unmodified, reviewed script with its expected primitive
// effects and harness calls. No Promise or iterator method is wrapped.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const prefix = "test/built-ins/AsyncFromSyncIteratorPrototype/";
// Each row gives the binding, its pre-test value, its value at return
// from asyncTest, its value after draining, and the ordered checks.
const plans = {
  "next/absent-value-not-passed.js": ["nextArgumentsLength",null,0,0,null,["zero"]],
  "next/for-await-iterator-next-rejected-promise-close.js": ["finallyCount",0,0,1,null,["reason","one","truth"]],
  "next/for-await-next-rejected-promise-close.js": ["returnCount",0,0,1,null,["reason","one","truth"]],
  "next/iterator-result-poisoned-wrapper.js": ["finallyCount",0,1,1,"CatchError",["throwsAsync","one"]],
  "next/next-result-poisoned-wrapper.js": ["returnCount",0,1,1,"CatchError",["throwsAsync","one"]],
  "next/yield-iterator-next-rejected-promise-close.js": ["finallyCount",0,0,1,"Reject",["throwsAsync","one"]],
  "next/yield-next-rejected-promise-close.js": ["returnCount",0,0,1,"Reject",["throwsAsync","one"]],
  "return/absent-value-not-passed.js": ["returnArgumentsLength",null,null,0,null,["zero"]],
  "return/return-null.js": ["returnGets",0,0,1,null,["one","one"]],
  "throw/iterator-result-rejected-promise-close.js": ["returnCount",0,0,1,"Reject",["throwsAsync","one","truth","undefined"]],
  "throw/throw-null.js": ["throwGets",0,0,1,"TypeError",["throwsAsync","truth","undefined"]],
  "throw/throw-result-poisoned-wrapper.js": ["returnCount",0,0,1,"CatchError",["throwsAsync","one","truth","undefined"]],
  "throw/throw-undefined-get-return-undefined.js": ["returnCount",0,0,1,"TypeError",["throwsAsync","one","truth","undefined"]],
  "throw/throw-undefined-poisoned-return.js": ["returnCount",0,0,1,"CatchError",["throwsAsync","one","truth","undefined"]],
  "throw/throw-undefined-return-not-object.js": ["returnCount",0,0,1,"TypeError",["throwsAsync","one","truth","undefined"]],
  "throw/throw-undefined-return-object.js": ["returnCount",0,0,1,"TypeError",["throwsAsync","one","truth","undefined"]],
  "throw/throw-undefined.js": [null,null,null,null,"TypeError",["throwsAsync","truth","undefined"]],
};

function planFor(path) {
  assert.ok(path.startsWith(prefix), path);
  const suffix = path.slice(prefix.length);
  assert.ok(Object.hasOwn(plans, suffix), path);
  const [key,before,early,after,ctor,checks] = plans[suffix];
  const trapped = checks[0] === "reason";
  const counted = key === "returnGets";
  return { key,before,early,after,ctor,checks,trapped,counted };
}

export function fromHelpersMetadata(row) {
  planFor(row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,["async"],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes, ["asyncHelpers.js"], row.path);
  assert.deepEqual(row.harness,
    ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],row.path);
  assert.ok(row.features.includes("async-iteration"),row.path);
}

const inspect = new Script(`({
  TypeError,
  promise: Promise.prototype,
  asyncFn: Object.getPrototypeOf(async function () {})
})`, {filename:"from-helpers-intrinsics.js"});

export function monitorFromHelpers(ctx, path) {
  const { key,before,early,after,ctor,checks,trapped,counted } = planFor(path);
  const realm = inspect.runInContext(ctx,{timeout:1000});
  const records = [];
  function snapshot() {
    return [key ? ctx[key] : undefined, trapped ? ctx.caught : undefined,
      counted ? ctx.iterationCount : undefined];
  }
  function watch(target, name) {
    const original = target[name];
    assert.equal(typeof original, "function", path);
    target[name] = new Proxy(original, {
      apply(fn, receiver, args) {
        const entry = { name,args,before:snapshot() };
        records.push(entry);
        entry.result = Reflect.apply(fn,receiver,args);
        entry.after = snapshot();
        return entry.result;
      }
    });
  }
  watch(ctx, "asyncTest");
  watch(ctx.assert, "throwsAsync");
  watch(ctx.assert, "sameValue");
  watch(ctx, "assert");
  watch(ctx, "$DONE");

  return result => {
    const atStart = [before ?? undefined, trapped ? false : undefined, counted ? 0 : undefined];
    const atReturn = [early ?? undefined, trapped ? false : undefined, counted ? 0 : undefined];
    const atEnd = [after ?? undefined, trapped ? true : undefined, counted ? 1 : undefined];
    assert.equal(result, undefined, path);
    assert.equal(records.length, checks.length + 2, path);
    const start = records[0];
    assert.equal(start.name,"asyncTest",path);
    assert.equal(start.args.length,1,path);
    assert.equal(Object.getPrototypeOf(start.args[0]),realm.asyncFn,path);
    assert.deepEqual(start.before, atStart, path);
    assert.deepEqual(start.after, atReturn, path);
    assert.equal(start.result, undefined, path);
    const values = { zero:0, one:1, reason:"reject", undefined:undefined };
    for (const [i,check] of checks.entries()) {
      const r = records[i+1];
      if (check === "throwsAsync") {
        assert.equal(r.name,"throwsAsync",path);
        assert.equal(r.args[0],ctor === "TypeError" ? realm.TypeError : ctx[ctor],path);
        assert.equal(typeof r.args[0],"function",path);
        assert.equal(Object.getPrototypeOf(r.args[1]),realm.asyncFn,path);
        assert.deepEqual(r.before,atStart,path);
        assert.deepEqual(r.after,atReturn,path);
        assert.ok(types.isPromise(r.result),path);
        assert.equal(Object.getPrototypeOf(r.result),realm.promise,path);
        continue;
      }
      assert.deepEqual(r.before,atEnd,path);
      assert.deepEqual(r.after,atEnd,path);
      assert.equal(r.result,undefined,path);
      if (check === "truth") {
        assert.equal(r.name,"assert",path);
        assert.equal(r.args[0],true,path);
      } else {
        assert.ok(Object.hasOwn(values,check),path);
        assert.equal(r.name,"sameValue",path);
        assert.ok(r.args.length >= 2,path);
        assert.equal(r.args[0],values[check],path);
        assert.equal(r.args[1],values[check],path);
      }
    }
    const done = records.at(-1);
    assert.equal(done.name,"$DONE",path);
    assert.equal(done.args.length,0,path);
    assert.equal(done.result,undefined,path);
    assert.deepEqual(done.before,atEnd,path);
    assert.deepEqual(done.after,atEnd,path);
    assert.deepEqual(snapshot(),atEnd,path);
  };
}
