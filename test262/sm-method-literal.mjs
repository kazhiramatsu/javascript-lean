import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { constructorErrors } from "./sm-method-grammar.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/staging/sm/class/methDefn.js",{"sha256":"031bcf23a3e6aaf65748195df36ba7d17f0735c789c6be7a2f91d6aa6f0b7ce2","kind":"literal","probes":1072,"profile":"smMethodLiteral","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smMethodLiteral", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smMethodLiteral") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Keep the original page's two loops intact. No replacement for eval or
// extra invocation of any generated method is needed.
const count = 1000;
const indices = Array.from({length: count}, (_, i) => i);
const names = [...indices.map(i => "foo" + i), "bar"];
const spelling = "({" + indices.map(i => "['foo' + " + i + "]() {return 'ok';}, ").join("") +
  "['bar']() {return 'all ok'}});";
const expected = [
  5, "hey", 0, 0, 1, 1, 2, 1, 2,
  5, "hey", 6, 7, true, 9, 0, 1, 2, 3, 4, 2, 3,
  true, true, true, 4, undefined, false,
  ...Array(count).fill("ok"), "all ok",
  "hey", "hey", "hey", 5, 3, 1, 1, 4, 4, 4, 4, 4, 4, "method"
];

export const smMethodLiteral = makeObserver(cases, (ctx, row, mode, spec, source) => {
  gate.requireSource(row, spec, source);
  const { path } = row;
  const objectParent = ctx.Object.prototype;
  const functionParent = ctx.Function.prototype;
  const keyFor = ctx.Symbol.keyFor;
  const generated = new Set();
  const ctor = constructorErrors(ctx, path, source, 27);
  let at = 0, caught = 0, first, inherited, mixed, dynamicObj;

  function method(o, key, name, length, proto = false) {
    const d = Object.getOwnPropertyDescriptor(o, key);
    assert.ok(d && d.writable && d.configurable && d.enumerable, path);
    assert.equal(typeof d.value, "function", path);
    assert.equal(Object.getPrototypeOf(d.value), functionParent, path);
    assert.equal(d.value.length, length, path);
    assert.equal(d.value.name, name, path);
    assert.equal(Object.hasOwn(d.value, "prototype"), proto, path);
    return d.value;
  }
  function accessor(o, key, get, set) {
    const d = Object.getOwnPropertyDescriptor(o, key);
    assert.ok(d && d.configurable && d.enumerable && !("value" in d), path);
    for (const [name, enabled, length] of [["get",get,0], ["set",set,1]]) {
      if (!enabled) {
        assert.equal(d[name], undefined, path);
        continue;
      }
      assert.equal(typeof d[name], "function", path);
      assert.equal(d[name].name, name + " " + key, path);
      assert.equal(d[name].length, length, path);
      assert.ok(!Object.hasOwn(d[name], "prototype"), path);
    }
  }
  const finishErrors = observeClassThrows(ctx, path,
    [...Array(27).fill(ctx.SyntaxError), ctx.TypeError, ctx.ReferenceError], (callback, i) => {
      assert.equal(i, caught++, path);
      assert.equal(callback.length, 0, path);
      if (i < 27) {
        assert.equal(at, i < 17 ? 0 : 9, path);
        assert.equal(ctor.count(), i, path);
        ctor.arm();
      } else {
        assert.equal(ctor.count(), 27, path);
        assert.equal(ctx.obj.meth, 3, path);
        assert.equal(at, i === 27 ? count + 34 : expected.length, path);
        if (i === 28) assert.ok(!("method" in ctx), path);
      }
    });
  const original = ctx.assert.sameValue;
  ctx.assert.sameValue = new Proxy(original, { apply(fn, self, args) {
    assert.equal(self, ctx.assert, path);
    assert.ok(at < expected.length, path);
    assert.equal(args.length, 2, path);
    assert.equal(args[0], expected[at], path);
    assert.equal(args[1], expected[at], path);
    assert.equal(ctor.count(), at < 9 ? 17 : 27, path);
    assert.equal(caught, at < 9 ? 17 : at < count + 34 ? 27 : 28, path);
    const pos = at < 28 ? at : at < 28 + count ? 28 : at - count + 1;
    if (pos < 9) {
      method(ctx.b, "a", "a", [0,0,0,1,1,1,2,2,2][pos]);
      assert.notEqual(ctx.b, first, path);
      first = ctx.b;
    } else if (pos <= 14) {
      if (pos === 9) {
        mixed = ctx.b;
        assert.deepEqual(Reflect.ownKeys(mixed), ["a","d","e","f"], path);
        method(mixed, "e", "e", 0);
      }
      assert.equal(ctx.b, mixed, path);
      accessor(mixed, "f", true, true);
      assert.equal(Object.hasOwn(mixed, "h"), pos === 14, path);
      if (pos === 14) assert.equal(mixed.h, 9, path);
    } else if (pos <= 19) {
      assert.equal(ctx.i, 3, path);
      assert.deepEqual(Reflect.ownKeys(ctx.a), names.slice(0,5), path);
      const key = names[pos-15];
      method(ctx.a, key, key, 0, pos === 15);
    } else if (pos <= 21) {
      const u = ctx.unique_sym, r = ctx.registered_sym;
      assert.notEqual(u, r, path);
      assert.equal(keyFor(u), undefined, path);
      assert.equal(keyFor(r), "2", path);
      assert.deepEqual(Reflect.ownKeys(ctx.a), [u,r], path);
      method(ctx.a, u, "[1]", 0);
      method(ctx.a, r, "[2]", 0);
    } else if (pos <= 27) {
      assert.equal(ctx.b.value, method(ctx.a, "b", "b", 0), path);
      assert.equal(Object.getPrototypeOf(ctx.b), objectParent, path);
      assert.deepEqual(Reflect.ownKeys(ctx.b), ["value","writable","enumerable","configurable"], path);
    } else if (pos <= 29) {
      const i = at - 28;
      assert.equal(ctx.i, i, path);
      if (i === 0) {
        dynamicObj = ctx.obj;
        assert.equal(ctx.code, spelling, path);
        assert.deepEqual(Reflect.ownKeys(dynamicObj), names, path);
        assert.equal(Object.getPrototypeOf(dynamicObj), objectParent, path);
      }
      assert.equal(ctx.obj, dynamicObj, path);
      const callee = method(ctx.obj, names[i], names[i], 0);
      assert.ok(!generated.has(callee), path);
      generated.add(callee);
    } else if (pos === 30) {
      inherited = ctx.obj;
      assert.notEqual(inherited, dynamicObj, path);
      method(inherited, "meth", "meth", 0);
    } else if (pos === 31) {
      assert.equal(Object.getPrototypeOf(ctx.obj2), inherited, path);
      assert.deepEqual(Reflect.ownKeys(ctx.obj2), [], path);
      assert.equal(ctx.obj2.meth, inherited.meth, path);
    } else if (pos === 32) method(ctx.obj, "a", "a", 0);
    else if (pos === 33) method(ctx.obj, "meth", "meth", 0);
    else if (pos === 34) assert.equal(ctx.obj.meth, 3, path);
    else if (pos <= 36) method(ctx.a, "b", "b", 1);
    else if (pos === 37) method(ctx.a, "static", "static", 0);
    else if (pos === 38) accessor(ctx.a, "static", true, false);
    else accessor(ctx.a, "static", false, true);
    at++;
    return Reflect.apply(fn, self, args);
  }});
  return output => {
    ctx.assert.sameValue = original;
    finishErrors();
    ctor.finish();
    assert.equal(output, undefined, path);
    assert.equal(at, expected.length, path);
    assert.equal(caught, 29, path);
    assert.equal(at + caught, spec.probes, path);
    assert.equal(generated.size, count + 1, path);
    assert.equal(ctx.i, count, path);
    assert.equal(ctx.code, spelling, path);
    assert.equal(Object.getPrototypeOf(ctx.obj2), inherited, path);
    assert.equal(ctx.obj.meth, 3, path);
  };
});
