import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/detached-array-buffer-checks.js",{"sha256":"f92646b85d65580c5d9a2cd0cf882b44cc3c4ac48f1a93e3ac0fd1b8f34eae2f","kind":"poison","probes":21,"profile":"smTypedPoison","detach":1}],
  ["test/staging/sm/TypedArray/from_typedarray_fastpath_detached.js",{"sha256":"3de31dfc3623e66de33cf6bb34c707eff37a32d70aac42304a59422e88111f59","kind":"from","probes":1,"profile":"smTypedPoison","detach":1}],
]);

const sequence = [
  ["copyWithin", 1], ["entries", 0], ["fill", 1], ["filter", 1],
  ["find", 1], ["findIndex", 1], ["forEach", 1], ["indexOf", 1],
  ["includes", 1], ["join", 1], ["keys", 0], ["lastIndexOf", 1],
  ["map", 1], ["reduce", 1], ["reduceRight", 1], ["reverse", 0],
  ["slice", 2], ["some", 1], ["values", 0], ["every", 1], ["sort", 1],
];

export const smTypedPoison = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const batch = spec.kind === "poison";
  const ctor = ctx.Int32Array;
  const { proto, original, state } = typedSlots(ctx, path, ctor);
  const n = batch ? 8 : 4;
  let phase = "init", view, backing, pos = 0, proxies = 0;
  function step(from, to) {
    assert.equal(phase, from, path);
    phase = to;
  }
  if (batch) {
    const arrayBuffer = ctx.ArrayBuffer;
    ctx.ArrayBuffer = new Proxy(arrayBuffer, {
      construct(fn, args, nt) {
        step("init", "buffer");
        assert.deepEqual([...args], [32], path);
        assert.equal(nt, ctx.ArrayBuffer, path);
        backing = Reflect.construct(fn, args, nt);
        return backing;
      },
    });
    ctx.Int32Array = new Proxy(ctor, {
      construct(fn, args, nt) {
        step("buffer", "created");
        assert.equal(nt, ctx.Int32Array, path);
        assert.equal(args.length, 1, path);
        assert.equal(args[0], backing, path);
        view = Reflect.construct(fn, args, nt);
        state(view, backing, n, false);
        return view;
      },
    });
    // The var initializer stores the function itself. Calling it would
    // have to reach this Proxy constructor before reaching a trap.
    ctx.Proxy = new Proxy(ctx.Proxy, {
      construct(fn, args, nt) {
        proxies++;
        return Reflect.construct(fn, args, nt);
      },
    });
    for (const [name] of sequence) {
      proto[name] = new Proxy(proto[name], {
        apply(fn, self, args) {
          step("assert", "call");
          const [method, arity] = sequence[pos++];
          assert.equal(name, method, path);
          assert.equal(self, view, path);
          state(view, backing, n, true);
          assert.equal(typeof ctx.POISON, "function", path);
          assert.equal(args.length, arity, path);
          for (const arg of args) assert.equal(arg, ctx.POISON, path);
          try {
            Reflect.apply(fn, self, args);
          } catch (e) {
            step("call", "detached");
            assert.equal(Object.getPrototypeOf(e), ctx.TypeError.prototype, path);
            throw e;
          }
          assert.fail("method accepted the detached view");
        },
      });
    }
  } else {
    // Preserve the built-ins used by the VM's TypedArray.from fast path.
    // In particular do not replace @@iterator, values or Int32Array.
    assert.equal(ctor.from, Object.getPrototypeOf(ctor).from, path);
    assert.equal(proto[Symbol.iterator], proto.values, path);
  }
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
    apply(fn, self, args) {
      step(batch ? "created" : "init", "detached");
      if (!batch) {
        view = ctx.ta;
        backing = original(view);
      }
      assert.equal(self, undefined, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], backing, path);
      state(view, backing, n, false);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      state(view, backing, n, true);
      return result;
    },
  });
  const checked = observeClassThrows(ctx, path, Array(spec.probes).fill(ctx.TypeError), (_, i) => {
    step("detached", "assert");
    assert.equal(i, pos, path);
    state(view, backing, n, true);
  });
  return result => {
    checked();
    assert.equal(result, undefined, path);
    state(view, backing, n, true);
    assert.equal(proxies, 0, path);
    if (batch) {
      assert.equal(phase, "detached", path);
      assert.equal(pos, sequence.length, path);
      assert.equal(pos, spec.probes, path);
      assert.equal(typeof ctx.POISON, "function", path);
    } else {
      assert.equal(phase, "assert", path);
      assert.equal(ctx.ta, view, path);
      assert.equal(ctx.Int32Array, ctor, path);
      assert.equal(proto[Symbol.iterator], proto.values, path);
      assert.throws(() => Reflect.apply(proto[Symbol.iterator], view, []), ctx.TypeError);
    }
  };
});
