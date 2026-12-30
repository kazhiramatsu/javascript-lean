import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/innerBinding.js",{"sha256":"7358fd7c46d13e8042746f6faefff7b0ee64edfcfef0cee4a6b61fcf11e69dbb","kind":"scope","probes":13,"profile":"smClassEnvironments","dynamic":true}],
]);


const gate = pinned(cases, new Map([
  ["smClassEnvironments", { flags: [], modes: ["sloppy", "strict"] }]
]));

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassEnvironments") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Inspect global lexical bindings only after completion. Leave direct eval,
// both constructors, their methods and the iteration protocol untouched.
export const smClassEnvironments = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const { path } = row;
  gate.requireSource(row, spec, source);
  const original = ctx.eval, callbacks = new Set();
  let count = 0, saved;
  const thrown = observeClassThrows(ctx, path,
    [ctx.TypeError, ctx.TypeError, ctx.TypeError, ctx.TypeError,
      ctx.ReferenceError, ctx.ReferenceError],
    (fn, i) => {
      assert.equal(count, 0, path);
      assert.equal(callbacks.size, i, path);
      assert.ok(!callbacks.has(fn), path);
      assert.equal(ctx.eval, original, path);
      assert.equal(Object.getPrototypeOf(fn), ctx.Function.prototype, path);
      assert.equal(Object.hasOwn(fn, "prototype"), false, path);
      callbacks.add(fn);
    });
  const expected = [false, false, 4, 4, 4, 13];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, receiver, args) {
      assert.equal(receiver, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(callbacks.size, 6, path);
      assert.equal(args[0], args[1], path);
      if (count < expected.length) {
        assert.equal(args[0], expected[count], path);
      } else {
        assert.equal(count, expected.length, path);
        saved = args[0];
        assert.equal(typeof saved, "function", path);
        assert.equal(saved.name, "X", path);
        assert.equal(saved.prototype.constructor, saved, path);
        assert.equal(saved.prototype.f.name, "f", path);
        assert.equal(saved.prototype.f.length, 0, path);
        assert.equal(Object.getPrototypeOf(saved), ctx.Function.prototype, path);
      }
      count++;
      const result = Reflect.apply(fn, receiver, args);
      assert.equal(result, undefined, path);
      return result;
    }
  });
  return result => {
    thrown();
    assert.equal(result, undefined, path);
    assert.equal(ctx.eval, original, path);
    assert.equal(count + callbacks.size, spec.probes, path);
    const pair = new Script("[Foof,Foo]").runInContext(ctx, { timeout: 1000 });
    assert.equal(pair.length, 2, path);
    assert.equal(pair[0].name, "Foof", path);
    assert.equal(pair[0].prototype.tryBreak.name, "tryBreak", path);
    assert.equal(pair[1].name, "Foo", path);
    assert.equal(pair[1].method.name, "method", path);
    assert.equal(Object.hasOwn(pair[1].prototype, "test"), false, path);
    assert.equal(Object.hasOwn(ctx, "Foo"), false, path);
    assert.equal(Object.hasOwn(ctx, "Foof"), false, path);
    assert.equal(new Set([pair[0], pair[1], saved]).size, 3, path);
  };
});
