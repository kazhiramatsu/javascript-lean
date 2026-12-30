import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/fields-instance-class-name-binding-eval.js",{"sha256":"263f39a2d5bba09fb6658101053ef3cdbd0003b542d0f72592c9a398173aaf2d","kind":"instance","probes":6,"profile":"smFieldBindingEval","dynamic":true}],
  ["test/staging/sm/class/fields-instance-class-name-binding.js",{"sha256":"d47c93f1794179debfb39ae37ef24ee9698e99649efbf60a0c3d1c8060914a9c","kind":"instance","probes":6,"profile":"smFieldBinding"}],
  ["test/staging/sm/class/fields-static-class-name-binding-eval.js",{"sha256":"4bbcfa90183a6a5aa63b7ad065423ff66fc1120f1f9b5e99ab28a869abd819ae","kind":"static","probes":8,"profile":"smFieldBindingEval","dynamic":true}],
  ["test/staging/sm/class/fields-static-class-name-binding.js",{"sha256":"1ef6bde37d23e9eda83e3b7490ffaf200eb51a8c1d11550f30c1f81b89c0005c","kind":"static","probes":8,"profile":"smFieldBinding"}],
]);


const gate = pinned(cases, new Map([
  ["smFieldBindingEval", { flags: [], modes: ["sloppy", "strict"] }]
]));

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smFieldBindingEval") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// The original assertions see only the result of an instance read, so
// no instance is created here. Static descriptors remain observable.
function install(ctx, row, mode, spec, source) {
  const { path } = row;
  if (spec.dynamic) gate.requireSource(row, spec, source);
  const original = ctx.eval;
  const onClass = spec.kind === "static";
  const order = onClass ? [0, 1, 2, 3, 3, 4, 4] : [0, 1, 2, 2, 3, 3];
  const names = onClass ? ["C", "Inner", "C", "C", "Inner"] : ["C", "Inner", "C", "Inner"];
  const classes = [], arrows = new Map();
  let seen = 0, errors = 0;
  const finish = observeClassThrows(ctx, path, onClass ? [ctx.ReferenceError] : [], () => {
    assert.equal(seen, 2, path);
    assert.equal(ctx.eval, original, path);
    errors++;
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, receiver, args) {
      assert.equal(ctx.eval, original, path);
      assert.equal(receiver, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(errors, onClass && seen >= 2 ? 1 : 0, path);
      const cls = args[0], index = order[seen++];
      assert.equal(typeof cls, "function", path);
      assert.equal(cls, args[1], path);
      assert.equal(cls.name, names[index], path);
      assert.equal(cls.length, 0, path);
      assert.equal(Object.getPrototypeOf(cls), ctx.Function.prototype, path);
      assert.equal(Object.getPrototypeOf(cls.prototype), ctx.Object.prototype, path);
      assert.equal(cls.prototype.constructor, cls, path);
      assert.equal(Object.hasOwn(cls.prototype, "field"), false, path);
      if (index === classes.length) {
        assert.ok(!classes.includes(cls), path);
        classes.push(cls);
      } else assert.equal(cls, classes[index], path);
      const desc = Object.getOwnPropertyDescriptor(cls, "field");
      if (!onClass) assert.equal(desc, undefined, path);
      else {
        assert.equal(desc.writable, true, path);
        assert.equal(desc.enumerable, true, path);
        assert.equal(desc.configurable, true, path);
        if (index < 2) assert.equal(desc.value, cls, path);
        else {
          const arrow = desc.value;
          assert.equal(typeof arrow, "function", path);
          assert.equal(arrow.length, 0, path);
          assert.equal(arrow.name, "field", path);
          assert.equal(Object.hasOwn(arrow, "prototype"), false, path);
          assert.equal(Object.getPrototypeOf(arrow), ctx.Function.prototype, path);
          if (arrows.has(cls)) assert.equal(arrow, arrows.get(cls), path);
          else {
            assert.ok(![...arrows.values()].includes(arrow), path);
            arrows.set(cls, arrow);
          }
        }
      }
      const result = Reflect.apply(fn, receiver, args);
      assert.equal(result, undefined, path);
      return result;
    }
  });
  return result => {
    finish();
    assert.equal(result, undefined, path);
    assert.equal(ctx.eval, original, path);
    assert.equal(classes.length, names.length, path);
    assert.equal(arrows.size, onClass ? 3 : 0, path);
    assert.equal(order.length, seen, path);
    assert.equal(errors + seen, spec.probes, path);
  };
}
const observer = profile => makeObserver(new Map([...cases].filter(([, r]) =>
  r.profile === profile)), install);
export const smFieldBinding = observer("smFieldBinding");
export const smFieldBindingEval = observer("smFieldBindingEval");
