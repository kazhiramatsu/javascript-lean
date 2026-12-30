import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/defaultConstructorDerivedSpread.js",{"sha256":"fc744dfc09b4a564c8af58fb4231cae83ea3f5750e631385edf47304d5c9d04f","kind":"implicit","probes":2,"profile":"smSuperSpread"}],
  ["test/staging/sm/class/superCallSpreadCall.js",{"sha256":"828023ee3fdada3c38e4d5722f481a7764b2899d7e69035b9ce1032fe8ae59fe","kind":"explicit","probes":8,"profile":"smSuperSpread"}],
]);

const links = new Map([
  ["implicit", new Script("[Base,Derived]")],
  ["explicit", new Script("[base,doTest,testRest]")]
]);

export const smSuperSpread = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const implicit = spec.kind === "implicit";
  const inputs = new Set(), events = [], results = new Set();
  const proto = ctx.Array.prototype, slot = ctx.Symbol.iterator;
  const original = proto[slot], oldError = ctx.Error;
  let comparisons = 0, errors = 0;
  const row = [1, 2, 3, true];

  if (implicit) {
    ctx.Error = new Proxy(oldError, {
      construct(fn, args, target) {
        errors++;
        return Reflect.construct(fn, args, target);
      }
    });
  } else {
    proto[slot] = new Proxy(original, {
      apply(fn, self, args) {
        assert.equal(args.length, 0, path);
        assert.equal(Object.getPrototypeOf(self), proto, path);
        assert.equal(self.length, 3, path);
        assert.ok(!inputs.has(self), path);
        inputs.add(self);
        events.push("open");
        const it = Reflect.apply(fn, self, args);
        let i = 0;
        Object.defineProperty(it, "next", {
          value: new Proxy(it.next, {
            apply(next, receiver, args) {
              assert.equal(args.length, 0, path);
              assert.equal(receiver, it, path);
              const r = Reflect.apply(next, receiver, args);
              assert.ok(i < 4 && !results.has(r), path);
              results.add(r);
              assert.equal(Object.getPrototypeOf(r), ctx.Object.prototype, path);
              assert.equal(r.done, i === 3, path);
              assert.equal(r.value, i === 3 ? undefined : i + 1, path);
              events.push(r.done ? "end" : r.value);
              i++;
              return r;
            }
          })
        });
        return it;
      }
    });
  }

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], row[comparisons % 4], path);
      assert.equal(args[1], row[comparisons % 4], path);
      events.push("compare");
      comparisons++;
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      return result;
    }
  });

  return result => {
    try {
      assert.equal(comparisons, spec.probes, path);
      assert.equal(errors, 0, path);
      const classes = links.get(spec.kind).runInContext(ctx, { timeout:1000 });
      const parent = classes[0];
      assert.equal(parent.length, implicit ? 2 : 3, path);
      for (let i = 1; i < classes.length; i++) {
        const child = classes[i];
        assert.equal(child.length, !implicit && i === 1 ? 1 : 0, path);
        assert.equal(Object.getPrototypeOf(child), parent, path);
        assert.equal(Object.getPrototypeOf(child.prototype), parent.prototype, path);
      }
      if (implicit) {
        assert.equal(Object.getPrototypeOf(result), classes[1].prototype, path);
        assert.equal(Reflect.ownKeys(result).length, 0, path);
        assert.deepEqual(events, ["compare", "compare"], path);
        const desc = Object.getOwnPropertyDescriptor(proto, slot);
        assert.notEqual(desc.value, original, path);
        assert.equal(typeof desc.value, "function", path);
        assert.equal(desc.enumerable, false, path);
        assert.equal(desc.writable, true, path);
        assert.equal(desc.configurable, true, path);
        assert.equal(proto.values, original, path);
      } else {
        assert.equal(result, undefined, path);
        assert.equal(inputs.size, 2, path);
        assert.equal(results.size, 8, path);
        const one = ["open", 1, 2, 3, "end", "compare", "compare", "compare", "compare"];
        assert.deepEqual(events, [...one, ...one], path);
      }
    } finally {
      proto[slot] = original;
      ctx.Error = oldError;
    }
  };
});
