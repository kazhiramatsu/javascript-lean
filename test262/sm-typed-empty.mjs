import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-non-detached.js",{"sha256":"895ea2a46b57bb5b2fad7f0693f426ae7eb6f0e730b35a684fd9f9b33cfb6853","kind":"sources","probes":20,"profile":"smTypedEmpty","detach":20}],
]);

export const smTypedEmpty = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { native } = shell(ctx, path);
  const checked = native.map(ctor => typedSlots(ctx, path, ctor));
  const detached = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "detached").get;
  const length = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "byteLength").get;
  const blocks = new Set(), views = new Set();
  let transferred = 0, observed = 0, current;

  function state(block, dead) {
    assert.equal(Object.getPrototypeOf(block), ctx.ArrayBuffer.prototype, path);
    assert.equal(Reflect.apply(detached, block, []), dead, path);
    assert.equal(Reflect.apply(length, block, []), 0, path);
  }

  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
    apply(fn, self, args) {
      assert.equal(transferred, observed, path);
      const k = Math.floor(transferred/2), viaView = transferred % 2 === 0;
      const ctor = native[k], slots = checked[k];
      assert.equal(ctx.constructor, ctor, path);
      assert.equal(self, undefined, path);
      assert.equal(args.length, 1, path);
      current = args[0];
      state(current, false);
      assert.ok(!blocks.has(current), path);
      blocks.add(current);
      if (viaView) {
        assert.ok(!views.has(ctx.buf), path);
        views.add(ctx.buf);
        slots.state(ctx.buf, current, 0, false);
      } else {
        assert.equal(current, ctx.buffer, path);
        state(slots.original(ctx.buf), true);
      }

      // Before this transfer, the very same zero-length input constructs
      // successfully. A copy has new storage and a view aliases its input.
      const control = Reflect.construct(ctor, [viaView ? ctx.buf : current]);
      const backing = slots.original(control);
      slots.state(control, backing, 0, false);
      assert.equal(backing === current, !viaView, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      state(current, true);
      if (viaView) slots.state(ctx.buf, current, 0, true);
      state(backing, !viaView);
      transferred++;
      return result;
    },
  });
  const errors = observeClassThrows(ctx, path, Array(spec.probes).fill(ctx.TypeError), (_, i) => {
    assert.equal(observed++, i, path);
    assert.equal(transferred, observed, path);
    const k = Math.floor(i/2);
    assert.equal(ctx.constructor, native[k], path);
    assert.equal(i % 2 === 0 ? checked[k].original(ctx.buf) : ctx.buffer, current, path);
    state(current, true);
  });
  return result => {
    errors();
    assert.equal(transferred, spec.detach, path);
    assert.equal(views.size, native.length, path);
    assert.equal(blocks.size, 2*native.length, path);
    for (const b of blocks) state(b, true);
    assert.equal(result, undefined, path);
  };
});
