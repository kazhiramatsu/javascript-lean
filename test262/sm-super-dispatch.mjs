import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallBadDynamicSuperClass.js",{"sha256":"acdc3269ea905db4107d1f8ca7b9bb7ec9ad105ff70df5a1cac2659e808cdbb0","kind":"reused","probes":2,"profile":"smSuperDispatch"}],
  ["test/staging/sm/class/superCallInvalidBase.js",{"sha256":"0783fc8cef7562e55cb56cf7e18323b75556d9066f315a33ae5e110e523f1d16","kind":"null","probes":2,"profile":"smSuperDispatch"}],
  ["test/staging/sm/class/superCallProperBase.js",{"sha256":"8330d7b6b43dbe1995f4ed7f25251030700cf5f7fdfed0c8a628caa5c54748fa","kind":"changes","probes":4,"profile":"smSuperDispatch"}],
]);

export const smSuperDispatch = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const normal = spec.kind === "changes", nul = spec.kind === "null";
  const names = normal ? ["base1", "base2", "inst", "defaultInst"]
    : nul ? ["instance"] : ["base", "inst", "defaultInst"];
  const prototype = Object.getPrototypeOf;
  const sin = ctx.Math.sin;
  const extract = name => {
    assert.ok(names.includes(name), path);
    return new Script(name).runInContext(ctx, { timeout: 1000 });
  };
  let changes = 0, comparisons = 0, rejects = 0;
  const expected = [1, 2, 1, 2];
  const log = [];
  const checked = observeClassThrows(ctx, path, normal ? [] : [ctx.TypeError, ctx.TypeError], fn => {
    assert.equal(prototype(fn), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    const target = extract(nul ? "instance" : "inst");
    assert.equal(prototype(target), nul ? ctx.Function.prototype : sin, path);
    if (!nul) assert.equal(changes, rejects + 1, path);
    rejects++;
  });
  const oldSet = ctx.Object.setPrototypeOf;
  const spy = new Proxy(oldSet, {
    apply(fn, receiver, args) {
      assert.equal(nul, false, path);
      assert.equal(receiver, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.ok(changes < 2, path);
      const target = extract(normal && changes === 1 ? "defaultInst" : "inst");
      const base = extract(normal ? "base1" : "base");
      const replacement = normal ? extract("base2") : sin;
      assert.equal(args[0], target, path);
      assert.equal(args[1], replacement, path);
      assert.equal(prototype(target), normal || changes === 0 ? base : sin, path);
      const original = target.prototype;
      assert.equal(prototype(original), base.prototype, path);
      if (normal) assert.equal(comparisons, 2 * changes + 1, path);
      else assert.equal(rejects, changes, path);
      const result = Reflect.apply(fn, receiver, args);
      assert.equal(result, target, path);
      assert.equal(prototype(target), replacement, path);
      assert.equal(target.prototype, original, path);
      assert.equal(prototype(target.prototype), base.prototype, path);
      changes++;
      log.push(target);
      return result;
    }
  });
  ctx.Object.setPrototypeOf = spy;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.ok(normal && comparisons < 4, path);
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], expected[comparisons], path);
      assert.equal(args[1], expected[comparisons], path);
      const derived = extract(comparisons < 2 ? "inst" : "defaultInst");
      assert.equal(prototype(derived), extract(expected[comparisons] === 1 ? "base1" : "base2"), path);
      assert.equal(prototype(derived.prototype), extract("base1").prototype, path);
      comparisons++;
      const value = Reflect.apply(fn, self, args);
      assert.equal(value, undefined, path);
      return value;
    }
  });
  return result => {
    try {
      checked();
      assert.equal(ctx.Object.setPrototypeOf, spy, path);
      assert.equal(result, undefined, path);
      assert.equal(comparisons + rejects, spec.probes, path);
      assert.equal(changes, nul ? 0 : 2, path);
      for (const name of names) {
        const ctor = extract(name);
        assert.equal(Object.hasOwn(ctx, name), false, path);
        assert.equal(ctor.name, name, path);
        assert.equal(ctor.prototype.constructor, ctor, path);
        assert.equal(ctor.length, 0, path);
      }
      if (nul) {
        assert.equal(prototype(extract("instance").prototype), null, path);
      } else if (normal) {
        assert.notEqual(log[0], log[1], path);
      } else {
        // The second operation still names inst. defaultInst is declared
        // but neither mutated nor constructed in this Script.
        assert.equal(log[0], log[1], path);
        assert.equal(prototype(extract("defaultInst")), extract("base"), path);
        assert.equal(prototype(extract("defaultInst").prototype), extract("base").prototype, path);
      }
    } finally {
      ctx.Object.setPrototypeOf = oldSet;
    }
  };
});
