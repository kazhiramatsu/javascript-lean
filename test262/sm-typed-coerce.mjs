import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/write-out-of-bounds-tonumber.js",{"sha256":"e8d26e85d83f976eeadaf7db639c67117eb0865d2b335a437397b73b8f4d7465","kind":"write","probes":406,"profile":"smTypedCoerce","hooks":400}],
]);

export const smTypedCoerce = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const ctor = ctx.Int32Array, proto = Object.getPrototypeOf(ctor.prototype);
  const length = Object.getOwnPropertyDescriptor(proto, "length").get;
  const views = new Set(), holders = new Set();
  let current, pending, probes = 0, hooks = 0;
  function check(view) {
    assert.equal(Object.getPrototypeOf(view), ctor.prototype, path);
    assert.equal(Reflect.apply(length, view, []), 0, path);
    assert.equal(Object.hasOwn(view, "0"), false, path);
    assert.equal(view[0], undefined, path);
  }
  ctx.Int32Array = new Proxy(ctor, {
    construct(fn, args, nt) {
      assert.equal(current, undefined, path);
      assert.equal(nt, ctx.Int32Array, path);
      assert.deepEqual([...args], [0], path);
      assert.ok(views.size < 6, path);
      const view = Reflect.construct(fn, args, nt);
      check(view);
      assert.ok(!views.has(view), path);
      current = { view, phase: Math.floor(views.size / 2), seen: 0 };
      views.add(view);
      return view;
    },
  });
  for (const [name, phase] of [["set", 1], ["defineProperty", 2]]) {
    ctx.Reflect[name] = new Proxy(ctx.Reflect[name], {
      apply(fn, self, args) {
        assert.equal(self, ctx.Reflect, path);
        assert.equal(pending, undefined, path);
        assert.equal(current?.phase, phase, path);
        assert.equal(args.length, 3, path);
        assert.equal(args[0], current.view, path);
        assert.equal(args[1], 0, path);
        assert.ok(current.seen < 100, path);
        const holder = phase === 1 ? args[2] : args[2].value;
        if (current.seen === 0) {
          assert.ok(!holders.has(holder), path);
          holders.add(holder);
          current.operand = args[2];
          current.holder = holder;
        }
        assert.equal(holder, current.holder, path);
        assert.equal(args[2], current.operand, path);
        assert.deepEqual(Reflect.ownKeys(holder), ["valueOf"], path);
        assert.equal(typeof holder.valueOf, "function", path);
        if (phase === 2) {
          assert.deepEqual(Reflect.ownKeys(args[2]), ["value", "writable", "enumerable", "configurable"], path);
          for (const key of ["writable","enumerable","configurable"]) assert.equal(args[2][key], true, path);
        }
        const value = Reflect.apply(fn, self, args);
        assert.equal(value, phase === 1, path);
        check(current.view);
        pending = value;
        current.seen++;
        return value;
      },
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.ok(current, path);
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      probes++;
      if (pending !== undefined) {
        assert.deepEqual([...args], [pending, pending], path);
        pending = undefined;
      } else {
        assert.equal(current.seen, current.phase === 0 ? 0 : 100, path);
        const calls = current.phase === 2 ? 0 : 100;
        assert.deepEqual([...args], [calls, calls], path);
        hooks += args[0];
        check(current.view);
        current = undefined;
      }
      const value = Reflect.apply(fn, self, args);
      assert.equal(value, undefined, path);
      return value;
    },
  });
  return result => {
    assert.equal(current, undefined, path);
    assert.equal(pending, undefined, path);
    assert.equal(views.size, 6, path);
    assert.equal(holders.size, 4, path);
    assert.equal(probes, spec.probes, path);
    assert.equal(hooks, spec.hooks, path);
    assert.equal(ctx.i, 2, path);
    for (const view of views) check(view);
    assert.equal(result, undefined, path);
  };
});
