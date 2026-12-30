import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallOrder.js",{"sha256":"8988c3fb8a30d15fe593dc2889d5c1e6271e279d74838f11add6e43f436334db","kind":"order","probes":1,"profile":"smSuperOrder","mutations":2}],
]);

export const smSuperOrder = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const get = Object.getPrototypeOf;
  const lookup = [new Script("beforeSwizzle"), new Script("beforeThrow")];
  const constructors = [];
  const expected = [];
  const set = ctx.Object.setPrototypeOf, sin = ctx.Math.sin;
  let checked = 0;
  const end = observeClassThrows(ctx, path, expected, fn => {
    assert.equal(constructors.length, 2, path);
    assert.equal(get(constructors[0]), null, path);
    assert.equal(get(constructors[1]), sin, path);
    assert.equal(get(fn), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    assert.equal(++checked, 1, path);
  });
  const wrapped = new Proxy(set, {
    apply(fn, receiver, args) {
      const i = constructors.length;
      assert.ok(i < lookup.length, path);
      const target = lookup[i].runInContext(ctx, { timeout: 1000 });
      const next = i === 0 ? null : sin;
      assert.equal(receiver, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], target, path);
      assert.equal(args[1], next, path);
      assert.equal(get(target), ctx.base, path);
      assert.equal(get(target.prototype), ctx.base.prototype, path);
      assert.equal(typeof ctx.MyError, "function", path);
      if (i === 0) {
        assert.notEqual(ctx.MyError, ctx.TypeError, path);
        assert.equal(get(ctx.MyError.prototype), ctx.Object.prototype, path);
        expected.push(ctx.MyError);
      } else assert.equal(ctx.MyError, expected[0], path);
      const proto = target.prototype;
      const out = Reflect.apply(fn, receiver, args);
      assert.equal(out, target, path);
      assert.equal(get(target), next, path);
      assert.equal(target.prototype, proto, path);
      assert.equal(get(proto), ctx.base.prototype, path);
      constructors.push(target);
      return out;
    }
  });
  ctx.Object.setPrototypeOf = wrapped;
  return result => {
    try {
      end();
      assert.equal(ctx.Object.setPrototypeOf, wrapped, path);
      assert.equal(result, undefined, path);
      assert.equal(checked, spec.probes, path);
      assert.equal(constructors.length, spec.mutations, path);
      assert.notEqual(constructors[0], constructors[1], path);
      assert.equal(get(constructors[0]), null, path);
      assert.equal(get(constructors[1]), sin, path);
      for (const prop of ["thrower", "beforeSwizzle", "beforeThrow"])
        assert.equal(Object.hasOwn(ctx, prop), false, path);
    } finally {
      ctx.Object.setPrototypeOf = set;
    }
  };
});
