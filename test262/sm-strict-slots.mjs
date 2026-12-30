import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";
import { observePredicates, raisesType } from "./sm-strict-writes.mjs";

const cases = new Map([
  ["test/staging/sm/strict/10.6.js",{"sha256":"b40714650bb79ca2b9427513348ef0b65ee32710d4bbf063809238be97cf23cc","kind":"arguments","probes":8,"profile":"smStrictSlots","dynamic":true}],
  ["test/staging/sm/strict/15.3.5.1.js",{"sha256":"ed6ddc2e694e354aea2c95c9fb0807774fd344aa68702bc913ec40c36db0b0a6","kind":"length","probes":1,"profile":"smStrictSlots","dynamic":true}],
  ["test/staging/sm/strict/15.3.5.2.js",{"sha256":"e5c6f3ef754d80409f825505d502219cf37ebc93a080475f8600c4c9f54937ae","kind":"prototype","probes":1,"profile":"smStrictSlots","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictSlots");
export const { permitsEval, verifyEval } = gate;

const prefix = "(function f() {\nObject.defineProperties(arguments, {1: { writable: false },\n                                    2: { configurable: false },\n                                    3: { writable: false,\n                                        configurable: false }});\nreturn (";
const suffix = ");\n})(0, 1, 2, 3);";
function requests(kind) {
  if (kind === "length") return [{
    code: "var f = fn(); f.length = 1; f.length", loose: 3, strict: raisesType,
  }];
  if (kind === "prototype") return [{
    code: "var f = fn(); delete f.prototype", loose: false, strict: raisesType,
  }];
  assert.equal(kind, "arguments");
  const script = expr => prefix + expr + suffix;
  return [0, 1, 2, 3].flatMap(i => [
    { i, write: true, code: script(`arguments[${i}] = 42`),
      loose: 42, strict: (i % 2 === 0 ? 42 : raisesType) },
    { i, write: false, code: script(`delete arguments[${i}]`),
      loose: i < 2, strict: i < 2 ? true : raisesType },
  ]);
}

function functionResult(ctx, path, seen) {
  const original = ctx.fn;
  let target;
  ctx.fn = new Proxy(original, {
    apply(fn, self, args) {
      assert.equal(args.length, 0, path);
      assert.equal(target, undefined, path);
      target = Reflect.apply(fn, self, args);
      assert.equal(typeof target, "function", path);
      assert.equal(Object.getPrototypeOf(target), ctx.Function.prototype, path);
      assert.ok(!seen.has(target), path);
      seen.add(target);
      return target;
    },
  });
  return () => {
    ctx.fn = original;
    assert.equal(typeof target, "function", path);
    assert.equal(target.prototype.constructor, target, path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(target, "length"),
      { value: 3, writable: false, enumerable: false, configurable: true }, path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(target, "prototype"),
      { value: target.prototype, writable: true, enumerable: false, configurable: false }, path);
  };
}

function argumentResult(ctx, path, seen, q) {
  const original = ctx.Object.defineProperties;
  let target;
  const inspect = (defined, after) => {
    for (let i = 0; i < 4; ++i) {
      const d = Object.getOwnPropertyDescriptor(target, i);
      if (after && i === q.i && !q.write && i < 2) {
        assert.equal(d, undefined, path);
      } else {
        assert.deepEqual(d, {
          value: after && i === q.i && q.write && i % 2 === 0 ? 42 : i,
          writable: !defined || i % 2 === 0, enumerable: true, configurable: !defined || i < 2,
        }, path);
      }
    }
    assert.equal(target.length, 4, path);
  };
  ctx.Object.defineProperties = new Proxy(original, {
    apply(fn, self, args) {
      assert.equal(self, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(target, undefined, path);
      target = args[0];
      assert.equal(Object.getPrototypeOf(target), ctx.Object.prototype, path);
      assert.ok(!seen.has(target), path);
      seen.add(target);
      inspect(false, false);
      const out = Reflect.apply(fn, self, args);
      assert.equal(out, target, path);
      inspect(true, false);
      return out;
    },
  });
  return () => {
    ctx.Object.defineProperties = original;
    inspect(true, true);
  };
}

export const smStrictSlots = gate.observer((ctx, { path }, { kind }) => {
  const seen = new Set();
  return observePredicates(ctx, path, requests(kind), q =>
    kind === "arguments" ? argumentResult(ctx, path, seen, q) : functionResult(ctx, path, seen));
});
