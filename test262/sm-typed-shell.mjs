import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-not-callable.js",{"sha256":"8d5b962556835ce76dd37f774477fd277a9f573ca53928db9fbda59fdfca6409","kind":"call","probes":100,"profile":"smTypedShell"}],
  ["test/staging/sm/TypedArray/from_surfaces.js",{"sha256":"e4aac091b66a08120358a03e4e486e16c9336c5ee02e018cdbbde6d764bf6df7","kind":"descriptor","probes":100,"profile":"smTypedShell"}],
]);

const names = [
  "Int8Array", "Uint8Array", "Uint8ClampedArray", "Int16Array", "Uint16Array",
  "Int32Array", "Uint32Array", "Float32Array", "Float64Array", "Float16Array",
];
const widths = [1,1,1,2,2,4,4,4,8,2];

// The pinned shell exposes a distinct class for each shared constructor.
// Its display name alone cannot distinguish the two entries.
export function shell(ctx, path) {
  const native = ctx.typedArrayConstructors;
  const shared = ctx.sharedTypedArrayConstructors;
  const all = ctx.anyTypedArrayConstructors;
  for (const [xs,n] of [[native,10],[shared,10],[all,20]]) {
    assert.equal(Object.getPrototypeOf(xs), ctx.Array.prototype, path);
    assert.equal(xs.length, n, path);
    assert.ok(Object.isFrozen(xs), path);
  }
  assert.equal(new Set(all).size, all.length, path);
  assert.equal(new Set(all.map(c => c.prototype)).size, all.length, path);
  assert.equal(typeof ctx.SharedArrayBuffer, "function", path);
  const root = Object.getPrototypeOf(ctx.Int8Array);
  const prototype = root.prototype;
  assert.equal(Object.getPrototypeOf(root), ctx.Function.prototype, path);
  assert.equal(Object.getPrototypeOf(prototype), ctx.Object.prototype, path);
  for (let i = 0; i < all.length; i++) {
    const j = i % native.length, sh = i >= native.length, ctor = all[i];
    const name = names[j];
    assert.equal(ctor, sh ? shared[j] : native[j], path);
    assert.equal(native[j], ctx[name], path);
    assert.equal(ctor.name, name, path);
    assert.equal(ctor.length, sh ? 0 : 3, path);
    assert.equal(ctor.prototype.constructor, ctor, path);
    assert.equal(Object.getPrototypeOf(ctor), root, path);
    assert.equal(Object.getPrototypeOf(ctor.prototype), prototype, path);
    assert.equal(ctx.isSharedConstructor(ctor), sh, path);
    assert.equal(ctx.isFloatConstructor(ctor), name.startsWith("Float"), path);
    assert.equal(ctx.isUnsignedConstructor(ctor), name.startsWith("Uint"), path);
    for (const target of [ctor, ctor.prototype]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(target,"BYTES_PER_ELEMENT"),
        { value: widths[j], configurable: false, enumerable: false, writable: false }, path);
    }
  }
  return { native, shared, all, root, prototype };
}

function calls(ctx, path, all) {
  const F = ctx.Function.prototype;
  let current = -1, visited = -1;
  for (const [owner, name, k] of [[F,"call",2],[F,"apply",3],[ctx.Reflect,"apply",4]]) {
    owner[name] = new Proxy(owner[name], {
      apply(fn, self, args) {
        const ctor = k === 4 ? args[0] : self;
        if (all.includes(ctor)) {
          assert.equal(current % 5, k, path);
          assert.equal(current, visited + (k === 2 ? 3 : 1), path);
          visited = current;
          assert.equal(ctor, all[Math.floor(current/5)], path);
          assert.equal(self, k === 4 ? ctx.Reflect : ctor, path);
          assert.equal(args.length, k - 1, path);
          assert.equal(args[k === 4 ? 1 : 0], null, path);
          if (k > 2) {
            const array = args.at(-1);
            assert.equal(Object.getPrototypeOf(array), ctx.Array.prototype, path);
            assert.equal(array.length, 0, path);
          }
        }
        return Reflect.apply(fn, self, args);
      },
    });
  }
  const checked = observeClassThrows(ctx, path, Array(5*all.length).fill(ctx.TypeError), (_, i) => {
    current = i;
    assert.equal(ctx.constructor, all[Math.floor(i/5)], path);
  });
  return () => {
    checked();
    assert.equal(visited, 5*all.length-1, path);
  };
}

function descriptors(ctx, path, root, all) {
  const seen = new Set();
  const same = sameChecks(ctx, path, [...all].flatMap(() =>
    [[true,true],[false,false],[true,true],[1,1]]));
  let descriptor;
  ctx.Object.getOwnPropertyDescriptor = new Proxy(ctx.Object.getOwnPropertyDescriptor, {
    apply(fn, self, args) {
      assert.equal(ctx.constructor, all[seen.size], path);
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], root, path);
      assert.equal(args[1], "from", path);
      descriptor = Reflect.apply(fn, self, args);
      assert.equal(Object.getPrototypeOf(descriptor), ctx.Object.prototype, path);
      assert.ok(!seen.has(descriptor), path);
      seen.add(descriptor);
      assert.equal(descriptor.value, root.from, path);
      assert.equal(descriptor.writable, true, path);
      assert.equal(descriptor.enumerable, false, path);
      assert.equal(descriptor.configurable, true, path);
      return descriptor;
    },
  });
  const caught = observeClassThrows(ctx, path, Array(all.length).fill(ctx.TypeError), (_, i) => {
    assert.equal(ctx.constructor, all[i], path);
    assert.equal(ctx.desc, descriptor, path);
    assert.equal(seen.size, i + 1, path);
  });
  return () => {
    same();
    caught();
    assert.equal(seen.size, all.length, path);
  };
}

export const smTypedShell = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { all, root } = shell(ctx, path);
  assert.equal(spec.probes, 5*all.length, path);
  const finish = spec.kind === "call" ? calls(ctx, path, all) : descriptors(ctx, path, root, all);
  return result => {
    finish();
    assert.equal(ctx.constructor, all.at(-1), path);
    assert.equal(result, undefined, path);
  };
});
