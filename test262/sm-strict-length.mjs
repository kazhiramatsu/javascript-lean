import assert from "node:assert/strict";
import { makeObserver, sameChecks, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/regress-599159.js",{"sha256":"5dbccefd5ede9dfb1fb5a28e29e73245848664dfdd70fb8b84aedf6061aa78cf","kind":"inherited","probes":4,"profile":"smStrictLength"}],
]);


function parent(array, path) {
  assert.ok(Array.isArray(array), path);
  const d = Object.getOwnPropertyDescriptor(array, "length");
  assert.equal(d.value, 0, path);
  assert.equal(d.writable, true, path);
  assert.equal(d.enumerable, false, path);
  assert.equal(d.configurable, false, path);
  assert.equal(Object.hasOwn(array, "0"), false, path);
}

function fresh(receiver, name, value, path) {
  const d = Object.getOwnPropertyDescriptor(receiver, name);
  assert.equal(d.value, value, path);
  assert.equal(d.writable, true, path);
  assert.equal(d.enumerable, true, path);
  assert.equal(d.configurable, true, path);
}

function child(obj, proto, length, path) {
  assert.equal(Array.isArray(obj), false, path);
  assert.equal(Object.getPrototypeOf(obj), proto, path);
  parent(proto, path);
  if (length === undefined) {
    assert.equal(Reflect.ownKeys(obj).length, 0, path);
    assert.equal(obj.length, 0, path);
  } else fresh(obj, "length", length, path);
}

function trace(ctx, path) {
  const proto = ctx.Array.prototype;
  const parents = new Set();
  const children = new Set();
  const direct = [];
  let calls = 0;
  const push = proto.push;
  proto.push = new Proxy(push, {
    apply(fn, self, args) {
      assert.ok(calls < 2, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], "foo", path);
      const p = Object.getPrototypeOf(self);
      assert.equal(Object.getPrototypeOf(p), proto, path);
      assert.ok(!parents.has(p) && !children.has(self), path);
      assert.equal(Object.hasOwn(p, "constructor"), calls === 0, path);
      if (calls === 0) {
        assert.equal(p.constructor.name, "C", path);
        assert.equal(p.constructor.prototype, p, path);
        fresh(p, "constructor", p.constructor, path);
      } else assert.equal(p.constructor, ctx.Array, path);
      parents.add(p);
      children.add(self);
      child(self, p, undefined, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, 1, path);
      child(self, p, 1, path);
      fresh(self, "0", "foo", path);
      assert.deepEqual(Reflect.ownKeys(self), ["0", "length"], path);
      calls++;
      return result;
    },
  });
  ctx.Object.create = new Proxy(ctx.Object.create, {
    apply(fn, self, args) {
      assert.equal(self, ctx.Object, path);
      assert.equal(calls, 2, path);
      assert.equal(args.length, 1, path);
      assert.ok(direct.length < 2, path);
      const p = args[0];
      assert.equal(p, direct.length ? proto : ctx.a, path);
      assert.ok(!parents.has(p), path);
      if (!direct.length) fresh(p, "slowify", 1, path);
      else assert.equal(ctx.b, direct[0], path);
      const obj = Reflect.apply(fn, self, args);
      child(obj, p, undefined, path);
      assert.ok(!children.has(obj), path);
      children.add(obj);
      direct.push(obj);
      return obj;
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(calls, 2, path);
    assert.equal(direct.length, 2, path);
    assert.equal(children.size, 4, path);
    child(direct[0], ctx.a, 12, path);
    child(direct[1], proto, 12, path);
    assert.equal(ctx.b, direct[1], path);
    fresh(ctx.a, "slowify", 1, path);
  };
}

export const smStrictLength = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const { path } = row;
  const done = sameChecks(ctx, path, [[1, 1], [1, 1], [12, 12], [12, 12]]);
  return result => {
    assert.equal(result, undefined, path);
    done();
    parent(ctx.a, path);
    fresh(ctx.a, "slowify", 1, path);
    child(ctx.b, ctx.Array.prototype, 12, path);
    instrument(row, mode, spec, source, aux => trace(aux, path));
  };
});
