// External observations only. The proof uses the tokenized source, not
// this list. Never route an unreviewed script through the comparison.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const prefix = "test/built-ins/AsyncFromSyncIteratorPrototype/";
const expected = {
  "next/iterator-result-poisoned-done.js": ["saved"],
  "next/iterator-result-poisoned-value.js": ["saved"],
  "next/iterator-result-prototype.js": ["truth","truth","prototype"],
  "next/iterator-result-rejected.js": ["saved"],
  "next/iterator-result-unwrap-promise.js": ["one"],
  "next/return-promise.js": ["truth"],
  "return/iterator-result-poisoned-done.js": ["saved","done","undefined"],
  "return/iterator-result-poisoned-value.js": ["saved","done","undefined"],
  "return/iterator-result-unwrap-promise.js": ["fortyTwo","done","undefined"],
  "return/iterator-result.js": ["done","val","done","undefined"],
  "return/poisoned-get-return.js": ["saved","done","undefined"],
  "return/poisoned-return.js": ["saved","done","undefined"],
  "return/result-object-error.js": ["truth","done","undefined"],
  "return/return-undefined.js": ["done","undefined","done","undefined"],
  "throw/iterator-result-poisoned-done.js": ["saved","done","undefined"],
  "throw/iterator-result-poisoned-value.js": ["saved","done","undefined"],
  "throw/iterator-result-unwrap-promise.js": ["fortyTwo","done","undefined"],
  "throw/iterator-result.js": ["saved","done","undefined"],
  "throw/poisoned-get-throw.js": ["saved","done","undefined"],
  "throw/poisoned-throw.js": ["saved","done","undefined"],
  "throw/result-object-error.js": ["truth","done","undefined"],
};
const timeout = { timeout: 1000 };
const intrinsics = new Script("({ o: Object.prototype, p: Promise.prototype, e: Error.prototype })");
const syncResult = new Script(`(() => {
  const values = [];
  result.then(v => { values.push("ok",v); }, e => { values.push("error",e); });
  return values;
})()`, { filename: "sync-adapter-outcome.js" });

function profile(path, asyncFlag) {
  assert.ok(path.startsWith(prefix), path);
  const key = path.slice(prefix.length);
  assert.ok(Object.hasOwn(expected, key), path);
  assert.equal(asyncFlag, key !== "next/return-promise.js", path);
  return expected[key];
}

export function fromSyncMetadata(row, asyncFlag) {
  profile(row.path, asyncFlag);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,asyncFlag ? ["async"] : [],["sloppy","strict"]], row.path);
  assert.deepEqual(row.includes, [], row.path);
  assert.deepEqual(row.harness, asyncFlag ? ["assert.js","sta.js","doneprintHandle.js"] :
    ["assert.js","sta.js"], row.path);
  assert.ok(row.features.includes("async-iteration"), row.path);
}

// Wrap only harness calls. All tested intrinsics and the tested iterator
// are left untouched. completionMonitor is installed before these observers.
export function monitorFromSync(ctx, path, asyncFlag) {
  const plan = profile(path, asyncFlag);
  const { o,p,e } = intrinsics.runInContext(ctx, timeout);
  const calls = [];
  function trace(target, key) {
    const original = target[key];
    assert.equal(typeof original, "function", path);
    target[key] = new Proxy(original, {
      apply(f, receiver, args) {
        const result = Reflect.apply(f, receiver, args);
        calls.push({ key,args,result });
        return result;
      },
    });
  }
  trace(ctx.assert, "sameValue");
  trace(ctx, "assert");
  if (asyncFlag) trace(ctx, "$DONE");

  return result => {
    const expectedCount = plan.length + Number(asyncFlag);
    assert.equal(calls.length, expectedCount, path);
    if (plan.includes("saved")) assert.equal(Object.getPrototypeOf(ctx.thrownError), e, path);
    if (plan.includes("val")) assert.equal(ctx.val, "some specific return value", path);
    const values = { one: 1, fortyTwo: 42, val: ctx.val, saved: ctx.thrownError,
      done: true, undefined: undefined, prototype: o };
    for (const [i,name] of plan.entries()) {
      const call = calls[i];
      assert.equal(call.result, undefined, path);
      if (name === "truth") {
        assert.equal(call.key, "assert", path);
        assert.equal(call.args[0], true, path);
      } else {
        assert.ok(Object.hasOwn(values, name), path);
        assert.equal(call.key, "sameValue", path);
        assert.ok(call.args.length >= 2, path);
        assert.equal(call.args[0], values[name], path);
        assert.equal(call.args[1], values[name], path);
      }
    }
    const promise = asyncFlag ? result : ctx.result;
    assert.ok(types.isPromise(promise), path);
    assert.equal(Object.getPrototypeOf(promise), p, path);
    if (asyncFlag) {
      const done = calls.at(-1);
      assert.equal(done.key, "$DONE", path);
      assert.equal(done.args.length, 1, path);
      assert.equal(done.args[0], undefined, path);
    } else {
      assert.equal(result, undefined, path);
      // This probe runs after the unmodified script and its checkpoint.
      // The context must have microtaskMode set to afterEvaluate.
      const probe = syncResult.runInContext(ctx, timeout);
      assert.equal(probe.length, 2, path);
      assert.equal(probe[0], "ok", path);
      const item = probe[1];
      assert.equal(Object.getPrototypeOf(item), o, path);
      assert.deepEqual(Reflect.ownKeys(item), ["value","done"], path);
      assert.equal(item.value, undefined, path);
      assert.equal(item.done, true, path);
    }
  };
}
