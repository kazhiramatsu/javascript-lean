import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { int32Slots } from "./sm-typed-fill.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/with.js",{"sha256":"9be141bccf9427ae919de872805f0923274c0a8e0446de60d6856cb6baadd5a7","kind":"with","probes":18,"profile":"smTypedReplace","detach":9}],
]);

export const smTypedReplace = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { ctor, proto, slot, original, state } = int32Slots(ctx, path);
  const offsets = [-Infinity, -10, -0.5, -0, 0, 0.5, 10, Infinity, NaN];
  const views = new Set(), buffers = new Set(), holders = new Set(), errors = new Set();
  let event = "ready", i = 0, view, buffer, Err, shared, thrown;
  const early = () => i < offsets.length;
  function step(before, after) {
    assert.equal(event, before, path);
    event = after;
  }
  ctx.Int32Array = new Proxy(ctor, {
    construct(fn, args, nt) {
      step("ready", "live");
      assert.equal(nt, ctx.Int32Array, path);
      assert.ok(i < spec.probes, path);
      assert.deepEqual([...args], [5], path);
      view = Reflect.construct(fn, args, nt);
      buffer = original(view);
      assert.ok(!views.has(view) && !buffers.has(buffer), path);
      state(view, buffer, 5, false);
      views.add(view);
      buffers.add(buffer);
      return view;
    },
  });
  // The helper converts the third argument even when the assertion succeeds.
  ctx.Object.prototype.valueOf = new Proxy(ctx.Object.prototype.valueOf, {
    apply(fn, self, args) {
      const answer = Reflect.apply(fn, self, args);
      if (Err && self === Err) {
        step("message", "render");
        assert.equal(args.length, 0, path);
        assert.equal(answer, Err, path);
      }
      return answer;
    },
  });
  ctx.Function.prototype.toString = new Proxy(ctx.Function.prototype.toString, {
    apply(fn, self, args) {
      const answer = Reflect.apply(fn, self, args);
      if (Err && self === Err) {
        step("render", "checked");
        assert.equal(args.length, 0, path);
        assert.equal(answer, "class Err {}", path);
      }
      return answer;
    },
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws, {
    apply(fn, self, args) {
      step("live", early() ? "message" : "checked");
      assert.equal(self, ctx.assert, path);
      assert.ok(i < spec.probes, path);
      assert.equal(args.length, early() ? 3 : 2, path);
      if (i === 0) {
        Err = args[0];
        assert.equal(typeof Err, "function", path);
        assert.equal(Err.name, "Err", path);
        assert.equal(Object.getPrototypeOf(Err), ctx.Function.prototype, path);
        assert.equal(Object.getPrototypeOf(Err.prototype), ctx.Object.prototype, path);
      }
      assert.equal(args[0], early() ? Err : ctx.RangeError, path);
      if (early()) assert.equal(args[2], Err, path);
      thrown = undefined;
      const arrow = new Proxy(args[1], {
        apply(check, receiver, argv) {
          step("checked", "invoke");
          assert.equal(receiver, undefined, path);
          assert.equal(argv.length, 0, path);
          try {
            Reflect.apply(check, receiver, argv);
          } catch (e) {
            step("exit", "caught");
            assert.equal(e, thrown, path);
            throw e;
          }
          assert.fail("with completed normally");
        },
      });
      const result = Reflect.apply(fn, self, [args[0], arrow, ...args.slice(2)]);
      assert.equal(result, undefined, path);
      i++;
      step("caught", early() ? "live" : "ready");
      return result;
    },
  });
  Object.defineProperty(proto, "buffer", { ...slot, get: new Proxy(slot.get, {
    apply(fn, self, args) {
      step("converting", "buffer");
      assert.equal(early(), false, path);
      assert.equal(self, view, path);
      assert.equal(args.length, 0, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, buffer, path);
      return result;
    },
  }) });
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER, {
    apply(fn, self, args) {
      step("buffer", "detached");
      assert.equal(self, undefined, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], buffer, path);
      state(view, buffer, 5, false);
      const answer = Reflect.apply(fn, self, args);
      assert.equal(answer, undefined, path);
      state(view, buffer, 5, true);
      return answer;
    },
  });
  function hook(value) {
    assert.ok(!holders.has(value), path);
    holders.add(value);
    assert.deepEqual(Reflect.ownKeys(value), ["valueOf"], path);
    value.valueOf = new Proxy(value.valueOf, {
      apply(method, self, args) {
        step("with", "converting");
        assert.equal(self, value, path);
        assert.equal(args.length, 0, path);
        if (!early()) {
          const answer = Reflect.apply(method, self, args);
          step("detached", "converted");
          assert.equal(answer, 0, path);
          return answer;
        }
        try {
          Reflect.apply(method, self, args);
        } catch (e) {
          step("converting", "abrupt");
          assert.equal(Object.getPrototypeOf(e), Err.prototype, path);
          thrown = e;
          throw e;
        }
        assert.fail("throwing valueOf completed normally");
      },
    });
  }
  proto.with = new Proxy(proto.with, {
    apply(fn, self, args) {
      step("invoke", "with");
      assert.equal(self, view, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], offsets[i % offsets.length], path);
      if (i === 0) shared = args[1];
      if (early()) assert.equal(args[1], shared, path);
      if (i === 0 || !early()) hook(args[1]);
      state(view, buffer, 5, false);
      try {
        Reflect.apply(fn, self, args);
      } catch (e) {
        step(early() ? "abrupt" : "converted", "exit");
        state(view, buffer, 5, !early());
        if (early()) assert.equal(e, thrown, path);
        else thrown = e;
        const expected = early() ? Err : ctx.RangeError;
        assert.equal(e.constructor, expected, path);
        assert.equal(Object.getPrototypeOf(e), expected.prototype, path);
        assert.ok(!errors.has(e), path);
        errors.add(e);
        throw e;
      }
      assert.fail("with accepted invalid input");
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(event, "ready", path);
    assert.equal(i, spec.probes, path);
    assert.equal(errors.size, i, path);
    assert.equal(views.size, spec.detach + 1, path);
    assert.equal(buffers.size, views.size, path);
    assert.equal(holders.size, views.size, path);
    let first = true;
    for (const v of views) {
      state(v, original(v), 5, !first);
      if (first) assert.deepEqual([...v], [0, 0, 0, 0, 0], path);
      first = false;
    }
  };
});
