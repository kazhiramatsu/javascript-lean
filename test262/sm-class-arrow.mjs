import assert from "node:assert/strict";
import { Script } from "node:vm";
import { checkClassPair } from "./sm-class-eval.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/derivedConstructorArrowEvalBinding.js",{"sha256":"21cdffed08de57e84039a0290a74b0886ac19a4d88a39d7a7d8511e771e8587a","kind":"inside","probes":2,"profile":"smClassArrow"}],
  ["test/staging/sm/class/derivedConstructorArrowEvalClosed.js",{"sha256":"825958d72c473db370413ae44b38c2ff6083faecf2eb2e4cc58bed56fdb84754","kind":"shared","probes":2,"profile":"smClassArrow"}],
  ["test/staging/sm/class/derivedConstructorArrowEvalEscape.js",{"sha256":"c8735c4bf661d5af2e19c96214e2e2f8e7984597da09bcad5fc6c78b6d71cd84","kind":"escape","probes":1,"profile":"smClassArrow"}],
]);

export function checkArrow(ctx, path, callback, expected) {
  assert.equal(typeof callback, "function", path);
  assert.equal(Object.getPrototypeOf(callback), ctx.Function.prototype, path);
  assert.equal(Object.hasOwn(callback, "prototype"), false, path);
  assert.equal(callback.length, 0, path);
  assert.equal(callback.name, expected, path);
}

export const smClassArrow = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const escape = spec.kind === "escape";
  const errors = escape ? [] : [ctx.ReferenceError];
  const checked = observeClassThrows(ctx, path, errors, callback => {
    checkArrow(ctx, path, callback, spec.kind === "shared" ? "a1" : "arrow");
  });
  let comparisons = 0, value;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, receiver, args) {
      assert.equal(++comparisons, 1, path);
      checked();
      assert.equal(receiver, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], args[1], path);
      value = args[0];
      assert.ok(value && typeof value === "object", path);
      assert.equal(Reflect.ownKeys(value).length, 0, path);
      const proto = Object.getPrototypeOf(value);
      assert.equal(proto.constructor.prototype, proto, path);
      checkClassPair(ctx, path, proto.constructor, new Set([value]));
      const output = Reflect.apply(fn, receiver, args);
      assert.equal(output, undefined, path);
      return output;
    }
  });
  return result => {
    checked();
    assert.equal(comparisons, 1, path);
    assert.equal(comparisons + errors.length, spec.probes, path);
    assert.equal(result, escape ? undefined : value, path);
    for (const name of ["foo", "arrow", "a1", "a2"])
      assert.equal(Object.hasOwn(ctx, name), false, path);
    if (escape) {
      const { foo, arrow } = new Script("({foo, arrow})").runInContext(ctx, { timeout: 1000 });
      assert.equal(foo, value.constructor, path);
      assert.equal(foo.name, "foo", path);
      checkArrow(ctx, path, arrow, "arrow");
    }
  };
});
