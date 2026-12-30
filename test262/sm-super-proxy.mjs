import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallBadNewTargetPrototype.js",{"sha256":"9b8852e3ec339a35590a29501ffdaa377fcd483a08c2cda54eef3f03a6751483","kind":"frozen","probes":3,"profile":"smSuperProxy"}],
]);

// Additional read-only controls run after the unmodified Script. Capture
// the trap arguments, use the original handler body and check that the
// error arises after it returns its numeric report.
const contrast = new Script(`(() => {
  const fallback = Reflect.construct(base, [], lies);
  const results = [];
  for (const target of [inst, defaultInst]) {
    let called = 0, correct = false, value, failed = false;
    const handler = {get: new Proxy(get, {
      apply(fn, receiver, args) {
        called++;
        correct = fn === get && receiver === handler && args.length === 3 &&
          args[0] === target && args[1] === "prototype" && args[2] === proxy;
        value = Reflect.apply(fn, receiver, args);
        return value;
      }
    })};
    const proxy = new Proxy(target, handler);
    try { new proxy(); }
    catch (e) { failed = Object.getPrototypeOf(e) === TypeError.prototype; }
    results.push({called, correct, value, failed});
  }
  return {fallback, results};
})()`);

export const smSuperProxy = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const classes = ["inst", "defaultInst"];
  const expected = Array(spec.probes).fill(ctx.TypeError);
  const checked = observeClassThrows(ctx, path, expected, (callback, i) => {
    assert.equal(Object.getPrototypeOf(callback), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(callback, "prototype"), false, path);
    assert.equal("consruct" in ctx.Reflect, false, path);
    assert.equal(typeof ctx.Reflect.construct, "function", path);
    assert.equal(ctx.lies.prototype, 4, path);
    assert.equal(Object.getOwnPropertyDescriptor(ctx.lies, "prototype").writable, true, path);
    if (i > 0) {
      const cls = new Script(classes[i - 1]).runInContext(ctx, { timeout: 1000 });
      const desc = Object.getOwnPropertyDescriptor(cls, "prototype");
      assert.equal(desc.writable, false, path);
      assert.equal(desc.configurable, false, path);
      assert.equal(desc.enumerable, false, path);
      assert.equal(desc.value.constructor, cls, path);
      assert.equal(Object.getPrototypeOf(cls).name, "base", path);
    }
  });
  return result => {
    checked();
    assert.equal(result, undefined, path);
    const { fallback, results } = contrast.runInContext(ctx, { timeout: 1000 });
    assert.equal(Object.getPrototypeOf(fallback), ctx.Object.prototype, path);
    assert.equal(results.length, 2, path);
    for (const entry of results) {
      assert.equal(entry.called, 1, path);
      assert.equal(entry.correct, true, path);
      assert.equal(entry.value, 42, path);
      assert.equal(entry.failed, true, path);
    }
  };
});
