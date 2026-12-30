import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/15.4.5.1.js",{"sha256":"4bfd388f11ba9375888d5316a0dfca26a41137703444fa1123a35f47eab37d47","kind":"shrink","probes":3,"profile":"smStrictShrink"}],
]);

export const smStrictShrink = makeObserver(cases, (ctx, row, mode, spec) => {
  const { path } = row;
  assert.equal(mode, "sloppy", path);
  assert.deepEqual(row.flags, ["noStrict"], path);
  assert.deepEqual(row.features, [], path);
  assert.deepEqual(row.includes, ["compareArray.js"], path);
  const A = ctx.Array.prototype, Type = ctx.TypeError;
  const compare = ctx.assert.compareArray, throws = ctx.assert.throws;
  const order = [], arrays = new Set();
  let first, second, escaped, error;
  function contents(a, fixed) {
    assert.ok(Array.isArray(a), path);
    assert.equal(Object.getPrototypeOf(a), A, path);
    assert.deepEqual(Reflect.ownKeys(a), ["0", "1", "2", "length"], path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(a, "length"),
      { value: 3, writable: true, enumerable: false, configurable: false }, path);
    for (let i = 0; i < 3; ++i) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(a, String(i)),
        { value: i + 1, writable: true, enumerable: true, configurable: i !== 2 || !fixed }, path);
    }
  }
  ctx.assert.compareArray = new Proxy(compare, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      const [actual, expected] = args;
      assert.equal(actual, ctx.out.array, path);
      contents(actual, true);
      contents(expected, false);
      arrays.add(actual);
      arrays.add(expected);
      if (!first) {
        first = actual;
        escaped = ctx.out;
      } else {
        assert.equal(actual, second, path);
        assert.equal(ctx.out, escaped, path);
      }
      const r = Reflect.apply(fn, self, args);
      assert.equal(r, undefined, path);
      order.push("compare");
      return r;
    },
  });
  ctx.assert.throws = new Proxy(throws, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], Type, path);
      assert.equal(ctx.out, escaped, path);
      assert.equal(escaped.array, null, path);
      const callback = new Proxy(args[1], {
        apply(f, receiver, argv) {
          assert.equal(argv.length, 0, path);
          try {
            Reflect.apply(f, receiver, argv);
          } catch (cause) {
            assert.equal(Object.getPrototypeOf(cause), Type.prototype, path);
            assert.equal(cause.constructor, Type, path);
            assert.equal(error, undefined, path);
            error = cause;
            second = escaped.array;
            assert.notEqual(second, first, path);
            contents(second, true);
            order.push("throw");
            throw cause;
          }
          assert.fail(path + ": strict write returned normally");
        },
      });
      const r = Reflect.apply(fn, self, [Type, callback]);
      assert.equal(r, undefined, path);
      order.push("caught");
      return r;
    },
  });
  return result => {
    ctx.assert.compareArray = compare;
    ctx.assert.throws = throws;
    assert.equal(result, undefined, path);
    assert.deepEqual(order, ["compare", "throw", "caught", "compare"], path);
    assert.equal(order.length - 1, spec.probes, path);
    assert.equal(arrays.size, 4, path);
    assert.equal(ctx.out, escaped, path);
    assert.equal(escaped.array, second, path);
    contents(first, true);
    contents(second, true);
  };
});
