import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/derivedConstructorInlining.js",{"sha256":"add73a7f0b99f64ccc13eb296960d0d23b92c6646810b45f3be12eef5e8035a4","kind":"forward","probes":1100,"profile":"smClassLoop"}],
  ["test/staging/sm/class/derivedConstructorReturnPrimitive.js",{"sha256":"47d162df0d9790962adb3fb962335fd71320c28fba24235a5a5d85ada636b193","kind":"primitive","probes":1100,"profile":"smClassLoop"}],
  ["test/staging/sm/class/derivedConstructorTDZExplicitThis.js",{"sha256":"91ddb5d4a62e42c2214b6e03e5b6a2f94a35b1af40353bf367229f77b44e6482","kind":"read","probes":1100,"profile":"smClassLoop"}],
  ["test/staging/sm/class/derivedConstructorTDZOffEdge.js",{"sha256":"e6735f22f054579c129a8d29ac94f1d2e7b44f74c4a42814fd91911fc1ffbcb1","kind":"fall","probes":1100,"profile":"smClassLoop"}],
  ["test/staging/sm/class/derivedConstructorTDZReturnObject.js",{"sha256":"1ada345c6c5b667d289fbb67f076f9d42c51633ddb9c606553c0940c0a60cfbe","kind":"object","probes":0,"profile":"smClassLoop"}],
  ["test/staging/sm/class/derivedConstructorTDZReturnUndefined.js",{"sha256":"d7d8088a33b79691770ab79bdbc10290f90faaf6a35e39fa262bc6301c3e5962","kind":"undefined","probes":1100,"profile":"smClassLoop"}],
]);

// Preserve both invocation and thrown identity. Always pass the original
// exception back to the pinned assert.throws implementation.
export function observeClassThrows(ctx, path, expected, inspect = () => {}) {
  const errors = new Set();
  let seen = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws, {
    apply(fn, self, args) {
      const index = seen++, expectedCtor = expected[index];
      assert.ok(expectedCtor, path);
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], expectedCtor, path);
      assert.equal(typeof args[1], "function", path);
      inspect(args[1], index);
      let started = false, captured;
      const callback = new Proxy(args[1], {
        apply(target, receiver, argv) {
          assert.equal(started, false, path);
          started = true;
          assert.equal(argv.length, 0, path);
          assert.equal(receiver, undefined, path);
          try {
            return Reflect.apply(target, receiver, argv);
          } catch (e) {
            captured = e;
            throw e;
          }
        },
      });
      const result = Reflect.apply(fn, self, [args[0], callback]);
      assert.equal(result, undefined, path);
      assert.equal(started, true, path);
      assert.ok(captured, path);
      assert.equal(captured.constructor, expectedCtor, path);
      assert.equal(Object.getPrototypeOf(captured), expectedCtor.prototype, path);
      assert.ok(!errors.has(captured), path);
      errors.add(captured);
      return result;
    },
  });
  return () => {
    assert.equal(seen, expected.length, path);
    assert.equal(errors.size, seen, path);
  };
}

export const smClassLoop = makeObserver(cases, (ctx, { path }, mode, spec) => {
  const { kind, probes } = spec;
  const F = ctx.Function.prototype, O = ctx.Object.prototype;
  const type = kind === "primitive" ? ctx.TypeError : ctx.ReferenceError;
  const arrows = new Set();
  const checked = observeClassThrows(ctx, path, Array(probes).fill(type), fn => {
    assert.equal(Object.getPrototypeOf(fn), F, path);
    assert.equal(fn.length, 0, path);
    if (kind === "forward") {
      assert.equal(fn, ctx.intermediate, path);
    } else {
      assert.equal(Object.hasOwn(fn, "prototype"), false, path);
      assert.ok(!arrows.has(fn), path);
      arrows.add(fn);
    }
  });
  return result => {
    checked();
    assert.equal(arrows.size, kind === "forward" ? 0 : probes, path);
    assert.equal("i" in ctx, false, path);
    assert.equal(Object.hasOwn(ctx, "foo"), false, path);
    const cls = new Script("foo").runInContext(ctx, { timeout: 1000 });
    assert.equal(Object.getPrototypeOf(cls), F, path);
    assert.equal(Object.getPrototypeOf(cls.prototype), null, path);
    assert.equal(cls.prototype.constructor, cls, path);
    if (kind === "object") {
      assert.ok(result && typeof result === "object", path);
      assert.equal(Object.getPrototypeOf(result), O, path);
      assert.notEqual(result, cls.prototype, path);
      assert.equal(Reflect.ownKeys(result).length, 0, path);
    } else assert.equal(result, undefined, path);
  };
});
