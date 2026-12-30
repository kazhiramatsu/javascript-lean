import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallThisInit.js",{"sha256":"9afe28fc0a94c1197a1a81e43e9bd1295b86b395e86a6007b8b561e14c131d52","kind":"initialization","probes":6,"profile":"smSuperOnce"}],
]);

// Supplement the original assertions in the monitor's disposable realm.
// An inherited setter records exactly which fresh receivers are written.
// It re-creates the same own data property as the original plain write.
const writes = new Script(`(() => {
  function Target() {}
  const records = [];
  Object.defineProperty(Target.prototype, "prop", {
    set(value) {
      records.push(this);
      Object.defineProperty(this, "prop", { value, writable:true, enumerable:true, configurable:true });
    }
  });
  const out = [];
  for (const ctor of [willThrow, willStillThrow, canCatchThrow]) {
    const start = records.length;
    let error, result;
    try { result = Reflect.construct(ctor, [], Target); }
    catch (e) { error = e; }
    out.push({ ctor, error, result, records: records.slice(start) });
  }
  return { Target, out };
})()`);

export const smSuperOnce = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const ref = ctx.ReferenceError, seen = [];
  const caught = observeClassThrows(ctx, path, [ref, ref, ref], (callback, index) => {
    assert.equal(Object.getPrototypeOf(callback), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(callback, "prototype"), false, path);
    assert.equal(callback.length, 0, path);
    seen.push("throw" + index);
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], 42, path);
      assert.equal(args[1], 42, path);
      const value = Reflect.apply(fn, self, args);
      assert.equal(value, undefined, path);
      seen.push("read");
      return value;
    }
  });
  return completion => {
    caught();
    assert.equal(completion, undefined, path);
    assert.equal(seen.length, spec.probes, path);
    assert.deepEqual(seen, ["throw0","read","read","throw1","throw2","read"], path);
    const { Target, out } = writes.runInContext(ctx, { timeout: 1000 });
    assert.equal(out.length, 3, path);
    const allocations = new Set();
    for (let i = 0; i < out.length; i++) {
      const { ctor, error, result, records } = out[i];
      assert.equal(Object.getPrototypeOf(ctor), ctx.base, path);
      assert.equal(Object.getPrototypeOf(ctor.prototype), ctx.base.prototype, path);
      assert.equal(records.length, 2, path);
      for (const self of records) {
        assert.equal(Object.getPrototypeOf(self), Target.prototype, path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(self, "prop"),
          { value:42, writable:true, enumerable:true, configurable:true }, path);
        assert.ok(!allocations.has(self), path);
        allocations.add(self);
      }
      if (i === 2) {
        assert.equal(error, undefined, path);
        assert.equal(result, records[0], path);
      } else {
        assert.equal(result, undefined, path);
        assert.equal(Object.getPrototypeOf(error), ref.prototype, path);
        assert.equal(error.constructor, ref, path);
      }
    }
    assert.equal(allocations.size, 6, path);
  };
});
