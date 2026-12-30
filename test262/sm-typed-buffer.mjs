import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-undefined-args.js",{"sha256":"a89e6ee47adcf0875061ae23e5d66cfc69c70445c4d29e0f8411f0ca16c98f4b","kind":"length","probes":7,"profile":"smTypedBuffer"}],
  ["test/staging/sm/TypedArray/constructor_bad-args.js",{"sha256":"9672b2351641807a5158bc1b45d48dafed5b5b5d920d83ed6c69d52c61f810ad","kind":"range","probes":5,"profile":"smTypedBuffer"}],
]);

const good = [
  ["ab", [], 4], ["ab", [undefined], 4], ["ab", [undefined, undefined], 4],
  ["ab", [0], 4], ["ab", [0, undefined], 4], ["ab", [4], 3], ["ab", [4, undefined], 3],
];
const bad = [["AB", [-1]], ["AB", [2]], ["BC", []], ["AB", [16]], ["AB", [0, 4]]];

export const smTypedBuffer = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const lengths = spec.kind === "length";
  const calls = lengths ? good : bad;
  const sizes = lengths ? [["ab",16]] : [["AB",12], ["BC",14]];
  const bufCtor = ctx.ArrayBuffer, typedCtor = ctx.Int32Array;
  const shared = Object.getPrototypeOf(typedCtor.prototype);
  const size = Object.getOwnPropertyDescriptor(bufCtor.prototype, "byteLength").get;
  const length = Object.getOwnPropertyDescriptor(shared, "length");
  const offset = Object.getOwnPropertyDescriptor(shared, "byteOffset").get;
  const buffer = Object.getOwnPropertyDescriptor(shared, "buffer").get;
  const slots = new Map(), views = new Set(), failures = new Set();
  let pos = 0, pendingView, expecting = false, reads = 0;
  const checked = lengths
    ? sameChecks(ctx, path, calls.map(([, , n]) => [n, n]))
    : observeClassThrows(ctx, path, calls.map(() => ctx.RangeError), (_, i) => {
        assert.equal(expecting, false, path);
        assert.equal(i, pos, path);
        expecting = true;
      });
  ctx.ArrayBuffer = new Proxy(bufCtor, {
    construct(fn, args, target) {
      assert.equal(target, ctx.ArrayBuffer, path);
      assert.ok(slots.size < sizes.length, path);
      const [name, n] = sizes[slots.size];
      assert.deepEqual([...args], [n], path);
      const b = Reflect.construct(fn, args, target);
      assert.equal(Object.getPrototypeOf(b), bufCtor.prototype, path);
      assert.equal(Reflect.apply(size, b, []), n, path);
      assert.ok(![...slots.values()].includes(b), path);
      slots.set(name, b);
      return b;
    },
  });
  Object.defineProperty(shared, "length", { ...length, get: new Proxy(length.get, {
    apply(fn, self, args) {
      assert.ok(lengths && pendingView, path);
      assert.equal(self, pendingView, path);
      assert.equal(args.length, 0, path);
      const n = Reflect.apply(fn, self, args);
      assert.equal(n, calls[reads++][2], path);
      pendingView = undefined;
      return n;
    },
  }) });
  ctx.Int32Array = new Proxy(typedCtor, {
    construct(fn, args, target) {
      assert.equal(target, ctx.Int32Array, path);
      assert.equal(slots.size, sizes.length, path);
      assert.equal(pendingView, undefined, path);
      assert.equal(expecting, !lengths, path);
      assert.ok(pos < calls.length, path);
      const [name, rest, expected] = calls[pos++];
      const selected = slots.get(name);
      assert.equal(ctx[name], selected, path);
      assert.equal(args[0], selected, path);
      assert.deepEqual([...args].slice(1), rest, path);
      expecting = false;
      let view;
      try {
        view = Reflect.construct(fn, args, target);
      } catch (e) {
        assert.equal(lengths, false, path);
        assert.equal(Object.getPrototypeOf(e), ctx.RangeError.prototype, path);
        assert.ok(!failures.has(e), path);
        failures.add(e);
        throw e;
      }
      assert.ok(lengths, path);
      assert.ok(!views.has(view), path);
      views.add(view);
      assert.equal(Object.getPrototypeOf(view), typedCtor.prototype, path);
      assert.equal(Reflect.apply(buffer, view, []), selected, path);
      assert.equal(Reflect.apply(offset, view, []), rest[0] ?? 0, path);
      assert.equal(Reflect.apply(length.get, view, []), expected, path);
      pendingView = view;
      return view;
    },
  });
  return result => {
    checked();
    assert.equal(result, undefined, path);
    assert.equal(pos, spec.probes, path);
    assert.equal(pendingView, undefined, path);
    assert.equal(expecting, false, path);
    assert.equal(reads, lengths ? spec.probes : 0, path);
    assert.equal(views.size, reads, path);
    assert.equal(failures.size, lengths ? 0 : spec.probes, path);
    for (const [name, n] of sizes) {
      assert.equal(ctx[name], slots.get(name), path);
      assert.equal(Reflect.apply(size, slots.get(name), []), n, path);
    }
  };
});
