import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/fill-detached.js",{"sha256":"5fafbc367793abf94c966f879f323e932fb9f69c0e126c924676ee8ea13976cd","kind":"fill","probes":8,"profile":"smTypedFill","detach":8}],
]);

// Capture the original accessors before installing narrowly scoped probes.
// Read through these originals when inspecting the backing store.
export function int32Slots(ctx, path) {
  const ctor = ctx.Int32Array;
  const proto = Object.getPrototypeOf(ctor.prototype);
  const slot = Object.getOwnPropertyDescriptor(proto, "buffer");
  const length = Object.getOwnPropertyDescriptor(proto, "length").get;
  const size = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "byteLength").get;
  const detached = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "detached").get;
  function original(view) {
    assert.equal(Object.getPrototypeOf(view), ctor.prototype, path);
    return Reflect.apply(slot.get, view, []);
  }
  function state(view, buffer, n, gone) {
    assert.equal(original(view), buffer, path);
    assert.equal(Object.getPrototypeOf(buffer), ctx.ArrayBuffer.prototype, path);
    assert.equal(Reflect.apply(detached, buffer, []), gone, path);
    assert.equal(Reflect.apply(size, buffer, []), gone ? 0 : n * 4, path);
    assert.equal(Reflect.apply(length, view, []), gone ? 0 : n, path);
  }
  return { ctor, proto, slot, original, state };
}

export const smTypedFill = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { ctor, proto, slot, original, state } = int32Slots(ctx, path);
  const sizes = [0, 1, 10, 4096, 0, 1, 10, 4096];
  const views = new Set(), buffers = new Set(), holders = new Set();
  let event = "ready", view, buffer, n, early;
  function step(before, after) {
    assert.equal(event, before, path);
    event = after;
  }
  ctx.Int32Array = new Proxy(ctor, {
    construct(fn, args, nt) {
      step("ready", "allocated");
      assert.equal(nt, ctx.Int32Array, path);
      assert.ok(views.size < sizes.length, path);
      early = views.size < 4;
      n = sizes[views.size];
      assert.deepEqual([...args], [n], path);
      view = Reflect.construct(fn, args, nt);
      buffer = original(view);
      state(view, buffer, n, false);
      assert.ok(!views.has(view) && !buffers.has(buffer), path);
      views.add(view);
      buffers.add(buffer);
      return view;
    },
  });
  Object.defineProperty(proto, "buffer", { ...slot, get: new Proxy(slot.get, {
    apply(fn, self, args) {
      step(early ? "allocated" : "valueOf", "buffer");
      assert.equal(self, view, path);
      assert.equal(args.length, 0, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, buffer, path);
      state(view, buffer, n, false);
      return result;
    },
  }) });
  const checked = observeClassThrows(ctx, path, sizes.map(() => ctx.TypeError), (_, i) => {
    assert.equal(i + 1, views.size, path);
    step(early ? "buffer" : "allocated", "assertion");
  });
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
    apply(fn, self, args) {
      step(early ? "valueOf" : "buffer", "detached");
      assert.equal(self, undefined, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], buffer, path);
      state(view, buffer, n, false);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      state(view, buffer, n, true);
      return result;
    },
  });
  proto.fill = new Proxy(proto.fill, {
    apply(fn, self, args) {
      step("assertion", "fill");
      assert.equal(self, view, path);
      assert.equal(args.length, 1, path);
      const value = args[0];
      assert.ok(!holders.has(value), path);
      holders.add(value);
      assert.deepEqual(Reflect.ownKeys(value), ["valueOf"], path);
      value.valueOf = new Proxy(value.valueOf, {
        apply(method, receiver, argv) {
          step("fill", "valueOf");
          assert.equal(receiver, value, path);
          assert.equal(argv.length, 0, path);
          const result = Reflect.apply(method, receiver, argv);
          step("detached", "converted");
          assert.equal(result, 123, path);
          return result;
        },
      });
      try {
        Reflect.apply(fn, self, args);
      } catch (e) {
        step("converted", "ready");
        state(view, buffer, n, true);
        assert.equal(Object.getPrototypeOf(e), ctx.TypeError.prototype, path);
        throw e;
      }
      assert.fail("fill accepted the detached buffer");
    },
  });
  return result => {
    checked();
    assert.equal(event, "ready", path);
    assert.equal(views.size, spec.probes, path);
    assert.equal(buffers.size, spec.detach, path);
    assert.equal(holders.size, spec.probes, path);
    for (const view of views) state(view, original(view), 0, true);
    assert.equal(result, undefined, path);
  };
});
