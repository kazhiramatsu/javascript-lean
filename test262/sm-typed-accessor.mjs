import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/getter-name.js",{"sha256":"061f31edb83c4f60fc482262c5809e793dbfb12616364ea0d5c5b8163813aed5","kind":"names","probes":6,"profile":"smTypedAccessor"}],
  ["test/staging/sm/TypedArray/toStringTag-cross-compartment.js",{"sha256":"434157f7c26c0cd9803030f442b490551abff4a34430d8940ea2c1c96915da1d","kind":"realm","probes":20,"profile":"smTypedAccessorRealm"}],
]);

function monitor(ctx, { path }, mode, spec) {
  const foreign = spec.kind === "realm";
  const prototype = Object.getPrototypeOf(ctx.Float32Array.prototype);
  const root = prototype.constructor;
  assert.equal(prototype, Object.getPrototypeOf(ctx.Int8Array.prototype), path);
  assert.equal(root, Object.getPrototypeOf(ctx.Float32Array), path);
  assert.equal(root.prototype, prototype, path);
  const list = foreign ? shell(ctx, path).all : undefined;
  const keys = foreign ? [Symbol.toStringTag] :
    [Symbol.species, "buffer", "byteLength", "byteOffset", "length", Symbol.toStringTag];
  const plan = keys.map(k => {
    const holder = k === Symbol.species ? root : prototype;
    const { get } = Object.getOwnPropertyDescriptor(holder, k);
    const name = "get " + (typeof k === "symbol" ? "[" + k.description + "]" : k);
    assert.equal(typeof get, "function", path);
    assert.equal(get.name, name, path);
    assert.equal(get.length, 0, path);
    return { holder, k, get, name };
  });
  const names = foreign ? [...list].map(c => c.name) : plan.map(p => p.name);
  assert.equal(names.length, spec.probes, path);
  const finish = sameChecks(ctx, path, names.map(s => [s,s]));
  const descriptors = new Set();
  const views = [];
  ctx.Object.getOwnPropertyDescriptor = new Proxy(ctx.Object.getOwnPropertyDescriptor, {
    apply(fn, self, args) {
      if (args[0] !== root && args[0] !== prototype) return Reflect.apply(fn, self, args);
      const expected = plan[descriptors.size];
      assert.ok(expected, path);
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], expected.holder, path);
      assert.equal(args[1], expected.k, path);
      const d = Reflect.apply(fn, self, args);
      assert.equal(Object.getPrototypeOf(d), ctx.Object.prototype, path);
      assert.ok(!descriptors.has(d), path);
      descriptors.add(d);
      assert.equal(d.get, expected.get, path);
      assert.equal(d.set, undefined, path);
      assert.equal(d.enumerable, false, path);
      assert.equal(d.configurable, true, path);
      assert.deepEqual(Object.keys(d), ["get", "set", "enumerable", "configurable"], path);
      return d;
    },
  });
  if (foreign) {
    ctx.Function.prototype.call = new Proxy(ctx.Function.prototype.call, {
      apply(fn, self, args) {
        if (self !== plan[0].get) return Reflect.apply(fn, self, args);
        assert.equal(args.length, 1, path);
        assert.equal(descriptors.size, 1, path);
        const result = Reflect.apply(fn, self, args);
        assert.equal(result, names[views.length], path);
        views.push(args[0]);
        return result;
      },
    });
  }
  const binding = name => new Script(name).runInContext(ctx, { timeout: 1000 });
  return output => {
    finish();
    assert.equal(output, undefined, path);
    assert.equal(descriptors.size, keys.length, path);
    if (!foreign) {
      assert.equal(binding("TypedArray"), root, path);
      return;
    }
    const other = binding("otherGlobal");
    assert.equal(binding("toStringTag"), plan[0].get, path);
    assert.equal(binding("TypedArrayPrototype"), prototype, path);
    assert.notEqual(other, ctx, path);
    assert.equal(views.length, names.length, path);
    assert.equal(new Set(views).size, names.length, path);
    const buffers = new Set();
    for (let i = 0; i < views.length; ++i) {
      const view = views[i], name = names[i];
      assert.notEqual(other[name], ctx[name], path);
      assert.ok(ctx.ArrayBuffer.isView(view), path);
      assert.equal(Object.getPrototypeOf(view), other[name].prototype, path);
      assert.equal(view.length, 0, path);
      assert.equal(view.byteOffset, 0, path);
      assert.equal(view.byteLength, 0, path);
      assert.equal(Object.getPrototypeOf(view.buffer), other.ArrayBuffer.prototype, path);
      assert.equal(view.buffer.byteLength, 0, path);
      buffers.add(view.buffer);
    }
    assert.equal(buffers.size, names.length, path);
  };
}

const part = profile => new Map([...cases].filter(([, spec]) => spec.profile === profile));
export const smTypedAccessor = makeObserver(part("smTypedAccessor"), monitor);
export const smTypedAccessorRealm = makeObserver(part("smTypedAccessorRealm"), monitor);
