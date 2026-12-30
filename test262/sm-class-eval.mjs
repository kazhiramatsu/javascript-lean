import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/derivedConstructorArrowEvalGetThis.js",{"sha256":"abba311e6b5bcee030ba8935d853de9a9899726663708d50c371bdfbbeafb632","kind":"get","probes":2,"profile":"smClassEval","dynamic":true,"groups":[2]}],
  ["test/staging/sm/class/derivedConstructorArrowEvalNestedSuperCall.js",{"sha256":"dd903586716c432b91922bb01fe05ac4ade7359ba16501b14b07dc559ad54d17","kind":"nested","probes":8,"profile":"smClassEval","dynamic":true,"groups":[2,2,2,2]}],
  ["test/staging/sm/class/derivedConstructorArrowEvalSuperCall.js",{"sha256":"e79e46399e8d500fc7048bea8bb2bca26d209b627514c0eb30f8c9473dff3478","kind":"super","probes":5,"profile":"smClassEval","dynamic":true,"groups":[3,2]}],
  ["test/staging/sm/class/uninitializedThisError.js",{"sha256":"f53f4a0743fbfcbe30096365a442ae5686e09ee52594349cbf459126f1eb0ad0","kind":"early","probes":8,"profile":"smClassEval","dynamic":true,"groups":[]}],
]);

const gate = pinned(cases, new Map([
  ["smClassEval", { flags: [], modes: ["sloppy", "strict"] }]
]));

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassEval") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Inspect only the links visible to the original assertions. Never
// instrument eval or call one of the constructors a second time.
export function checkClassPair(ctx, path, derived, seen) {
  const base = Object.getPrototypeOf(derived);
  assert.equal(typeof derived, "function", path);
  assert.equal(typeof base, "function", path);
  assert.equal(Object.getPrototypeOf(base), ctx.Function.prototype, path);
  assert.equal(Object.getPrototypeOf(derived.prototype), base.prototype, path);
  assert.equal(Object.getPrototypeOf(base.prototype), ctx.Object.prototype, path);
  for (const ctor of [derived, base]) {
    assert.equal(ctor.prototype.constructor, ctor, path);
    assert.equal(ctor.length, 0, path);
    for (const value of [ctor, ctor.prototype]) {
      assert.ok(!seen.has(value), path);
      seen.add(value);
    }
  }
}

export const smClassEval = makeObserver(cases, (ctx, row, mode, spec, source) => {
  gate.requireSource(row, spec, source);
  const { path } = row;
  const early = spec.kind === "early";
  const original = ctx.eval, objects = new Set(), arrows = new Set();
  const count = early ? spec.probes : 0;
  const thrown = observeClassThrows(ctx, path, Array(count).fill(ctx.ReferenceError), fn => {
    assert.equal(Object.getPrototypeOf(fn), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    assert.equal(fn.length, 0, path);
    assert.ok(!arrows.has(fn), path);
    arrows.add(fn);
  });
  let group = 0, index = 0, comparisons = 0, current;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], args[1], path);
      assert.ok(group < spec.groups.length, path);
      if (index === 0) {
        current = args[0];
        assert.ok(current && typeof current === "object" && !objects.has(current), path);
        assert.equal(Reflect.ownKeys(current).length, 0, path);
        objects.add(current);
        const proto = Object.getPrototypeOf(current);
        assert.equal(proto.constructor.prototype, proto, path);
        checkClassPair(ctx, path, proto.constructor, objects);
      }
      assert.equal(args[0], current, path);
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      comparisons++;
      if (++index === spec.groups[group]) { group++; index = 0; }
      return result;
    }
  });
  return result => {
    thrown();
    assert.equal(ctx.eval, original, path);
    assert.equal(arrows.size, count, path);
    assert.equal(group, spec.groups.length, path);
    assert.equal(index, 0, path);
    assert.equal(comparisons + count, spec.probes, path);
    assert.equal(result, current, path);
    if (early) {
      const names = ["TestNormal", "TestEval", "TestNestedEval", "TestArrow",
        "TestArrowEval", "TestEvalArrow", "TestTypeOf"];
      const classes = new Script("[" + names.join(",") + "]").runInContext(ctx, { timeout: 1000 });
      assert.equal(classes.length, names.length, path);
      for (let i = 0; i < names.length; i++) {
        assert.equal(Object.hasOwn(ctx, names[i]), false, path);
        assert.equal(classes[i].name, names[i], path);
        checkClassPair(ctx, path, classes[i], objects);
      }
    }
  };
});
