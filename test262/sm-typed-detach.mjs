import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/toReversed-detached.js",{"sha256":"2d472c32fdb7ef6d8ad2b800f9a1e6027aac3631dd42f9a23c989c0cb935a296","kind":"toReversed","probes":1,"profile":"smTypedDetach","detach":1}],
  ["test/staging/sm/TypedArray/toSorted-detached.js",{"sha256":"c6908dee6a895591779a0e30a2b9a1a8df5989284b90755d9a68b4aec21cb57e","kind":"toSorted","probes":1,"profile":"smTypedDetach","detach":1}],
  ["test/staging/sm/TypedArray/with-detached.js",{"sha256":"bedd4590ae1cf2921d5f137c94f23cf8af23c4a2ad190c7c48cfa4c46bd9b16c","kind":"with","probes":1,"profile":"smTypedDetach","detach":1}],
]);

export const smTypedDetach = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const proto = Object.getPrototypeOf(ctx.Int32Array.prototype);
  const get = (target, name) => Object.getOwnPropertyDescriptor(target, name).get;
  const current = get(proto, "buffer"), length = get(proto, "length");
  const detached = get(ctx.ArrayBuffer.prototype, "detached");
  const size = get(ctx.ArrayBuffer.prototype, "byteLength");
  let view, buffer, phase = "live";
  function checkDead() {
    assert.equal(ctx.ta, view, path);
    assert.equal(Reflect.apply(current, view, []), buffer, path);
    assert.equal(Reflect.apply(size, buffer, []), 0, path);
    assert.equal(Reflect.apply(detached, buffer, []), true, path);
    assert.equal(Reflect.apply(length, view, []), 0, path);
  }
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
    apply(fn, self, args) {
      assert.equal(phase, "live", path);
      assert.equal(self, undefined, path);
      assert.equal(args.length, 1, path);
      view = ctx.ta;
      buffer = args[0];
      assert.equal(Object.getPrototypeOf(view), ctx.Int32Array.prototype, path);
      assert.equal(Object.getPrototypeOf(buffer), ctx.ArrayBuffer.prototype, path);
      assert.equal(Reflect.apply(current, view, []), buffer, path);
      assert.equal(Reflect.apply(detached, buffer, []), false, path);
      assert.equal(Reflect.apply(size, buffer, []), 12, path);
      assert.equal(Reflect.apply(length, view, []), 3, path);
      assert.deepEqual([view[0], view[1], view[2]], [3, 2, 1], path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      checkDead();
      phase = "detached";
      return result;
    },
  });
  const checked = observeClassThrows(ctx, path, [ctx.TypeError], () => {
    assert.equal(phase, "detached", path);
    phase = "entered";
  });
  proto[spec.kind] = new Proxy(proto[spec.kind], {
    apply(fn, self, args) {
      assert.equal(phase, "entered", path);
      assert.equal(self, view, path);
      assert.deepEqual([...args], spec.kind === "with" ? [0, 0] : [], path);
      checkDead();
      try {
        Reflect.apply(fn, self, args);
      } catch (e) {
        assert.equal(Object.getPrototypeOf(e), ctx.TypeError.prototype, path);
        phase = "rejected";
        throw e;
      }
      assert.fail("detached view accepted");
    },
  });
  return result => {
    checked();
    assert.equal(phase, "rejected", path);
    assert.equal(result, undefined, path);
    checkDead();
  };
});
