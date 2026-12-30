import assert from "node:assert/strict";
import { Script } from "node:vm";
import { checkArrow } from "./sm-class-arrow.mjs";
import { checkClassPair } from "./sm-class-eval.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/derivedConstructorArrowEvalEscapeUninitialized.js",{"sha256":"0678d4c49dbdff228e2a95eea77ed6338a7e5194f937043b6900fd49ca601217","kind":"stashed","probes":4,"profile":"smClassStash"}],
]);

export const smClassStash = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const snapshot = new Script("({base, foo, superArrow, thisArrow, thisStash})");
  const sample = () => snapshot.runInContext(ctx, { timeout: 1000 });
  let init, get, value, base, derived, compared = 0;
  function unchanged(s) {
    assert.equal(s.base, base, path);
    assert.equal(s.foo, derived, path);
    assert.equal(s.superArrow, init, path);
    assert.equal(s.thisArrow, get, path);
  }
  function memo(s) {
    unchanged(s);
    assert.equal(s.thisStash, value, path);
    assert.equal(Object.getPrototypeOf(value), ctx.Object.prototype, path);
    assert.equal(Reflect.ownKeys(value).length, 1, path);
    const d = Object.getOwnPropertyDescriptor(value, "prop");
    assert.ok(d && d.value === 45 && d.configurable && d.writable && d.enumerable, path);
  }
  const finish = observeClassThrows(ctx, path, Array(3).fill(ctx.ReferenceError), (cb, i) => {
    const s = sample();
    if (i === 0) {
      base = s.base; derived = s.foo;
      assert.equal(Object.getPrototypeOf(derived), base, path);
      checkClassPair(ctx, path, derived, new Set());
      assert.equal(s.thisStash, undefined, path);
      unchanged(s);
      return;
    }
    if (i === 1) {
      init = s.superArrow; get = s.thisArrow;
      assert.notEqual(get, init, path);
      checkArrow(ctx, path, get, "thisArrow");
      checkArrow(ctx, path, init, "superArrow");
      assert.equal(cb, get, path);
      assert.equal(s.thisStash, undefined, path);
      unchanged(s);
      return;
    }
    assert.equal(i, 2, path);
    assert.equal(cb, init, path);
    value = s.thisStash;
    assert.ok(value && typeof value === "object", path);
    memo(s);
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, receiver, args) {
      finish();
      assert.equal(++compared, 1, path);
      assert.equal(receiver, ctx.assert, path);
      memo(sample());
      assert.equal(args.length, 2, path);
      for (const arg of args) assert.equal(arg, value, path);
      const result = Reflect.apply(fn, receiver, args);
      assert.equal(result, undefined, path);
      return result;
    }
  });
  return result => {
    finish();
    assert.equal(compared + 3, spec.probes, path);
    assert.equal(result, undefined, path);
    memo(sample());
    for (const name of ["base", "foo", "superArrow", "thisArrow", "thisStash"])
      assert.equal(Object.hasOwn(ctx, name), false, path);
  };
});
