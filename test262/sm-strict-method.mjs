import assert from "node:assert/strict";
import { makeObserver, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/primitive-this-no-writeback.js",{"sha256":"9acc5c3e516610177072a30e4f2ae144f1e2dacba12faae982352bcb1658e6c5","kind":"method","probes":3,"profile":"smStrictMethod"}],
]);


function result(ctx, path, value) {
  assert.equal(value, undefined, path);
  assert.equal(typeof ctx.f, "function", path);
  assert.ok(Array.isArray(ctx.a), path);
  assert.equal(Object.getPrototypeOf(ctx.a), ctx.Array.prototype, path);
  assert.equal(ctx.a.length, 2, path);
  assert.equal(ctx.a[0], ctx.f, path);
  assert.equal(ctx.a[1], "s", path);
}

// A separate realm instruments only the two Get receivers. The ordinary run
// must have created a fresh writable, enumerable, configurable data property.
function trace(ctx, path) {
  const proto = ctx.String.prototype;
  assert.equal("m" in proto, false, path);
  let calls = 0, method;
  Object.defineProperty(proto, "m", {
    set(value) {
      assert.equal(this, proto, path);
      assert.equal(calls++, 0, path);
      assert.equal(typeof value, "function", path);
      method = value;
    },
    get() {
      assert.equal(this, "s", path);
      assert.ok(calls === 1 || calls === 2, path);
      calls++;
      return method;
    },
    configurable: true,
  });
  return value => {
    result(ctx, path, value);
    assert.equal(calls, 3, path);
    assert.equal(method, ctx.f, path);
  };
}

export const smStrictMethod = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const { path } = row;
  const proto = ctx.String.prototype;
  assert.equal("m" in proto, false, path);
  let count = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assert.ok(count < spec.probes, path);
      const expected = count++ === 1 ? ctx.f : "s";
      assert.equal(args[0], expected, path);
      assert.equal(args[1], expected, path);
      return Reflect.apply(fn, self, args);
    },
  });
  return value => {
    result(ctx, path, value);
    assert.equal(count, spec.probes, path);
    const d = Object.getOwnPropertyDescriptor(proto, "m");
    assert.equal(d.value, ctx.f, path);
    assert.equal(d.enumerable, true, path);
    assert.equal(d.configurable, true, path);
    assert.equal(d.writable, true, path);
    instrument(row, mode, spec, source, aux => trace(aux, path));
  };
});
