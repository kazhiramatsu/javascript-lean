import assert from "node:assert/strict";

const omission = "test/built-ins/String/prototype/localeCompare/15.5.4.9_3.js";
const reverse = "test/built-ins/String/prototype/localeCompare/S15.5.4.9_A1_T2.js";
const paths = new Map([
  [omission, "742211073978ca028c9d8c60e3e2c3511b9ef2d9611c1e4e1d2f63e25bdf7177"],
  [reverse, "d339cd5a2fab8401ec7ff83babaad5aa537f0ada18e14bc052d168a7e5e44cd5"],
]);
const inputs = ["a", "t", "u", "undefined", "UNDEFINED", "nicht definiert", "xyz", "未定义"];

export const localeUnitsSite = name => paths.has(name);

export function localeUnitsMetadata(row, profile) {
  const path = row.path;
  assert(paths.has(path), path);
  assert.equal(profile, "stringLocaleUnits", path);
  assert.equal(row.sha256, paths.get(path), path);
  assert.deepEqual([row.phase, row.type, row.flags, row.features, row.includes, row.harness, row.modes],
    ["positive", null, [], [], [], ["assert.js", "sta.js"], ["sloppy", "strict"]], path);
}

function pairs(path) {
  assert(paths.has(path), path);
  if (path === reverse) return [["h", ["H"]], ["H", ["h"]]];
  return inputs.flatMap(x => [[x, []], [x, [undefined]], [x, [undefined]], [x, ["undefined"]]]);
}

function validate(path, outcomes) {
  assert(outcomes.every(n => n === -1 || Object.is(n, 0) || n === 1), path);
  if (path === reverse) {
    assert.equal(outcomes.length, 2, path);
    assert(outcomes[0] === -outcomes[1], path);
  } else {
    assert.equal(outcomes.length, 4 * inputs.length, path);
    for (let i = 0; i < outcomes.length; ++i) {
      assert.equal(outcomes[i], outcomes[i - (i % 4)], path);
    }
  }
}

// No locale is prescribed. Check the necessary scale and order at the
// finite set of call sites on the unmodified realm's own built-in.
export function requireLocaleUnits(ctx, path) {
  assert.equal(typeof ctx.Intl.Collator, "function", path);
  const target = ctx.String.prototype.localeCompare;
  const observed = pairs(path).map(([s, args]) => Reflect.apply(target, s, args));
  validate(path, observed);
}

// Run separately, after the normal Script in its independent realm.
export function traceLocaleUnits(ctx, script, path) {
  const calls = [];
  const proto = ctx.String.prototype;
  proto.localeCompare = new Proxy(proto.localeCompare, {
    apply(fn, self, args) {
      const value = Reflect.apply(fn, self, args);
      calls.push([self, [...args], value]);
      return value;
    },
  });
  assert.equal(script.runInContext(ctx, { timeout: 1500 }), undefined, path);
  assert.deepEqual(calls.map(([self, args]) => [self, args]), pairs(path), path);
  validate(path, calls.map(call => call[2]));
  if (path === omission) {
    assert.equal(ctx.i, inputs.length, path);
    assert.deepEqual([...ctx.thisValues], inputs, path);
  }
}
