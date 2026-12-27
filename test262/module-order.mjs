// Observe the original comparison and the actual completion channel.
// The rejection diagnostic runs alone with a listener for its one
// unhandled assertion promise. The normal lane keeps strict mode.
import assert from "node:assert/strict";
import { setImmediate } from "node:timers/promises";

export function validateOrder(row) {
  assert.deepEqual(row.features, ["top-level-await", "promise-with-resolvers"], row.path);
  assert.deepEqual(row.flags, ["module", "async"], row.path);
  assert.deepEqual(row.modes, ["module"], row.path);
  assert.deepEqual([row.phase,row.type], ["positive",null], row.path);
  assert.deepEqual(row.includes, ["compareArray.js"], row.path);
  assert.deepEqual(row.harness, ["assert.js","sta.js","doneprintHandle.js","compareArray.js"], row.path);
}

export function orderMonitor(ctx, label, rejected) {
  const done = [], printed = [], seen = [], failures = [], unhandled = [], late = [];
  const original = ctx.$DONE;
  ctx.$DONE = function (value) { done.push(value); return original(value); };
  ctx.print = message => printed.push(message);
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray, {
    apply(fn, self, args) {
      seen.push([Array.from(args[0]), Array.from(args[1])]);
      try { return Reflect.apply(fn, self, args); }
      catch (error) { failures.push(error); throw error; }
    },
  });
  const onFailure = (error, promise) => unhandled.push({ error, promise });
  const onLate = promise => late.push(promise);
  if (rejected) {
    process.on("unhandledRejection", onFailure);
    process.on("rejectionHandled", onLate);
  }
  return async () => {
    try {
      await setImmediate();
      assert.deepEqual(seen, [[rejected ? ["A","B"] : ["B","A"], ["B","A"]]], label);
      assert.deepEqual(done, rejected ? [] : [undefined], label);
      assert.deepEqual(printed, rejected ? [] : ["Test262:AsyncTestComplete"], label);
      assert.equal(failures.length, rejected ? 1 : 0, label);
      assert.equal(unhandled.length, failures.length, label);
      assert.deepEqual(late, [], label);
      if (rejected) {
        assert.equal(failures[0].constructor, ctx.Test262Error, label);
        assert.ok(failures[0] instanceof ctx.Test262Error, label);
        assert.equal(unhandled[0].error, failures[0], label);
      }
    } finally {
      if (rejected) {
        process.off("unhandledRejection", onFailure);
        process.off("rejectionHandled", onLate);
      }
    }
  };
}
