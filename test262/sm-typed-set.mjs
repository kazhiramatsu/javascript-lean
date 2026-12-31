import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/set-negative-offset.js",{"sha256":"63fd9a47cabf9df1cde4b2b0be8688144fb46dac4d50ded546e0f105725a6efe","kind":"negative","probes":1,"profile":"smTypedSet","detach":0}],
  ["test/staging/sm/TypedArray/set-detached-bigint.js",{"sha256":"b477c69d720be5916ce3aae4a639ba23dab91fc9cf9913f170bedecc2b178da6","kind":"getter","probes":1,"profile":"smTypedSetDetach","detach":1}],
]);

// Read the underlying private slots with captured intrinsics, bypassing
// the installed getter probe even after a real backing transfer.
export function typedSlots(ctx, path, ctor) {
  const proto = Object.getPrototypeOf(ctor.prototype);
  const slot = Object.getOwnPropertyDescriptor(proto, "buffer");
  const len = Object.getOwnPropertyDescriptor(proto, "length").get;
  const start = Object.getOwnPropertyDescriptor(proto, "byteOffset").get;
  const size = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "byteLength").get;
  const gone = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype, "detached").get;
  const width = ctor.BYTES_PER_ELEMENT;
  const original = view => Reflect.apply(slot.get, view, []);
  function state(view, buffer, n, detached, byteOffset = 0, bytes = n * width) {
    assert.equal(Object.getPrototypeOf(view), ctor.prototype, path);
    assert.equal(original(view), buffer, path);
    assert.equal(Object.getPrototypeOf(buffer), ctx.ArrayBuffer.prototype, path);
    assert.equal(Reflect.apply(gone, buffer, []), detached, path);
    assert.equal(Reflect.apply(size, buffer, []), detached ? 0 : bytes, path);
    assert.equal(Reflect.apply(len, view, []), detached ? 0 : n, path);
    assert.equal(Reflect.apply(start, view, []), detached ? 0 : byteOffset, path);
  }
  return { proto, slot, original, state };
}

function monitor(ctx, { path }, mode, spec) {
  const big = spec.kind === "getter";
  const name = big ? "BigInt64Array" : "Uint8Array";
  const ctor = ctx[name], error = big ? ctx.SyntaxError : ctx.RangeError;
  const { proto, slot, original, state } = typedSlots(ctx, path, ctor);
  const n = big ? 10 : 0;
  let event = "start", view, buffer, transfers = 0;
  function step(before, after) {
    assert.equal(event, before, path);
    event = after;
  }
  const done = observeClassThrows(ctx, path, [error], () => {
    step(big ? "live" : "start", "assert");
  });
  ctx[name] = new Proxy(ctor, {
    construct(fn, args, nt) {
      step(big ? "start" : "assert", "live");
      assert.equal(nt, ctx[name], path);
      assert.deepEqual([...args], big ? [n] : [], path);
      view = Reflect.construct(fn, args, nt);
      buffer = original(view);
      state(view, buffer, n, false);
      return view;
    },
  });
  if (big) {
    Object.defineProperty(proto, "buffer", { ...slot, get: new Proxy(slot.get, {
      apply(fn, self, args) {
        step("length", "buffer");
        assert.equal(self, view, path);
        assert.equal(args.length, 0, path);
        const answer = Reflect.apply(fn, self, args);
        assert.equal(answer, buffer, path);
        return answer;
      },
    }) });
    ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
      apply(fn, self, args) {
        step("buffer", "transfer");
        assert.equal(self, undefined, path);
        assert.equal(args.length, 1, path);
        assert.equal(args[0], buffer, path);
        state(view, buffer, n, false);
        const answer = Reflect.apply(fn, self, args);
        assert.equal(answer, undefined, path);
        state(view, buffer, n, true);
        transfers++;
        return answer;
      },
    });
  }
  function track(source) {
    assert.equal(Object.getPrototypeOf(source), ctx.Object.prototype, path);
    assert.deepEqual(Reflect.ownKeys(source), ["0", "length"], path);
    const desc = Object.getOwnPropertyDescriptor(source, "length");
    assert.equal(desc.set, undefined, path);
    assert.equal(desc.enumerable, true, path);
    assert.equal(desc.configurable, true, path);
    Object.defineProperty(source, "length", { ...desc, get: new Proxy(desc.get, {
      apply(fn, self, args) {
        step("set", "length");
        assert.equal(self, source, path);
        assert.equal(args.length, 0, path);
        const answer = Reflect.apply(fn, self, args);
        step("transfer", "returned");
        assert.equal(answer, 1, path);
        return answer;
      },
    }) });
    // Keep index zero as an ordinary data property.
    const value = Object.getOwnPropertyDescriptor(source, "0").value;
    assert.equal(Object.getPrototypeOf(value), ctx.Object.prototype, path);
    assert.deepEqual(Reflect.ownKeys(value), ["valueOf"], path);
    value.valueOf = new Proxy(value.valueOf, {
      apply(fn, self, args) {
        step("returned", "converted");
        assert.equal(self, value, path);
        assert.equal(args.length, 0, path);
        state(view, buffer, n, true);
        const answer = Reflect.apply(fn, self, args);
        assert.equal(answer, "huzzah!", path);
        return answer;
      },
    });
  }
  proto.set = new Proxy(proto.set, {
    apply(fn, self, args) {
      step(big ? "assert" : "live", "set");
      assert.equal(self, view, path);
      state(view, buffer, n, false);
      assert.equal(args.length, big ? 1 : 2, path);
      if (big) track(args[0]);
      else {
        assert.equal(Object.getPrototypeOf(args[0]), ctx.Array.prototype, path);
        assert.deepEqual(Reflect.ownKeys(args[0]), ["length"], path);
        assert.equal(args[0].length, 0, path);
        assert.equal(args[1], -1, path);
      }
      try {
        Reflect.apply(fn, self, args);
      } catch (e) {
        step(big ? "converted" : "set", "thrown");
        assert.equal(e.constructor, error, path);
        assert.equal(Object.getPrototypeOf(e), error.prototype, path);
        state(view, buffer, n, big);
        throw e;
      }
      assert.fail("set unexpectedly returned");
    },
  });
  return result => {
    done();
    assert.equal(event, "thrown", path);
    assert.equal(transfers, spec.detach, path);
    assert.equal(result, undefined, path);
    state(view, buffer, n, big);
  };
}

const selected = profile => new Map([...cases].filter(([, spec]) => spec.profile === profile));
export const smTypedSet = makeObserver(selected("smTypedSet"), monitor);
export const smTypedSetDetach = makeObserver(selected("smTypedSetDetach"), monitor);
