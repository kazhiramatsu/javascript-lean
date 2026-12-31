import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/prototype-constructor-identity.js",{"sha256":"8bc88b521f92fb5c821b9afc7f33b95c9694799f3f1f89d414c3c995dbbc5e57","kind":"keys","probes":106,"profile":"smTypedOwn"}],
]);

const methods = ["copyWithin", "subarray", "set"];
const ordinary = ["BYTES_PER_ELEMENT", "constructor"];
const extended = [...ordinary, "setFromBase64", "setFromHex", "toBase64", "toHex"];

export const smTypedOwn = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { all, root, prototype } = shell(ctx, path);
  const fp = ctx.Function.prototype;
  assert.notEqual(root, fp, path);
  const names = ctor => ctor === ctx.Uint8Array ? extended : ordinary;
  const checks = [
    [true,true,"%TypedArray% should be in constructors' [[Prototype]] chains"],
    [fp,fp,"%TypedArray%.prototype should inherit from Function.prototype"],
    [root,root,"bad %TypedArray%.prototype.constructor"],
    ...methods.map(() => [true,true]),
    ...[...all].flatMap(c => [
      [root,root],
      [ordinary[0],ordinary[0]],
      [ordinary[1],ordinary[1]],
      [names(c).length,names(c).length],
      [prototype,prototype,"prototype should inherit from %TypedArray%.prototype"],
    ]),
  ];
  assert.equal(checks.length, spec.probes, path);
  const finish = sameChecks(ctx, path, checks);
  const arrays = new Set();
  let shared, pending, ctor, searched = 0, sorted = 0, loops = 0, visits = 0;
  const ap = ctx.Array.prototype;
  ctx.Object.getOwnPropertyNames = new Proxy(ctx.Object.getOwnPropertyNames, {
    apply(fn, self, args) {
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 1, path);
      const xs = Reflect.apply(fn, self, args);
      assert.equal(Object.getPrototypeOf(xs), ap, path);
      assert.ok(!arrays.has(xs), path);
      arrays.add(xs);
      assert.equal(pending, undefined, path);
      if (shared === undefined) {
        assert.equal(args[0], prototype, path);
        assert.ok(xs.every(k => typeof k === "string"), path);
        assert.deepEqual([...xs].sort(), Object.getOwnPropertyNames(prototype).sort(), path);
        shared = xs;
      } else {
        assert.ok(ctor, path);
        assert.equal(args[0], ctor.prototype, path);
        assert.deepEqual([...xs].sort(), names(ctor), path);
        pending = xs;
      }
      return xs;
    },
  });
  ap.indexOf = new Proxy(ap.indexOf, {
    apply(fn, self, args) {
      if (!shared || self !== shared) return Reflect.apply(fn, self, args);
      assert.equal(args.length, 1, path);
      const name = methods[searched++];
      assert.equal(args[0], name, path);
      assert.equal(typeof Object.getOwnPropertyDescriptor(prototype, name).value, "function", path);
      const result = Reflect.apply(fn, self, args);
      assert.ok(result >= 0, path);
      assert.equal(result, Array.prototype.indexOf.call(self, name), path);
      return result;
    },
  });
  ap.sort = new Proxy(ap.sort, {
    apply(fn, self, args) {
      assert.ok(pending, path);
      assert.equal(self, pending, path);
      assert.equal(args.length, 0, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, self, path);
      assert.deepEqual([...self], names(ctor), path);
      ++sorted;
      pending = undefined;
      return result;
    },
  });
  ap.forEach = new Proxy(ap.forEach, {
    apply(fn, self, args) {
      if (self !== all) return Reflect.apply(fn, self, args);
      assert.equal(++loops, 1, path);
      assert.equal(searched, 3, path);
      assert.equal(args.length, 1, path);
      const cb = new Proxy(args[0], {
        apply(body, receiver, actuals) {
          assert.equal(receiver, undefined, path);
          assert.equal(actuals.length, 3, path);
          assert.equal(actuals[0], all[visits], path);
          assert.equal(actuals[1], visits, path);
          assert.equal(actuals[2], all, path);
          ctor = actuals[0];
          const result = Reflect.apply(body, receiver, actuals);
          assert.equal(result, undefined, path);
          assert.equal(sorted, ++visits, path);
          assert.equal(pending, undefined, path);
          ctor = undefined;
          return result;
        },
      });
      return Reflect.apply(fn, self, [cb]);
    },
  });
  return output => {
    finish();
    assert.equal(output, undefined, path);
    assert.equal(ctx.TypedArray, root, path);
    assert.equal(ctx.typedArrayProps, shared, path);
    assert.equal(loops, 1, path);
    assert.equal(visits, 20, path);
    assert.equal(arrays.size, 21, path);
    assert.equal(sorted, visits, path);
    assert.equal(searched, 3, path);
  };
});
