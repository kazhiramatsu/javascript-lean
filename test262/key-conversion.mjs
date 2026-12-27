import assert from "node:assert/strict";
import { Script } from "node:vm";

// GetValue writes the converted property key into the Reference Record.
// PutValue receives that same record. Capture the extra conversion on
// the pinned engine, including whether a write has already happened.
const root = "test/language/expressions/";
const arithmetic = "compound-assignment/left-hand-side-property-reference-topropertykey-once-";
const logical = op => "logical-assignment/lgcl-" + op + "-assignment-operator-topropertykey-once.js";
const values = { add: 5, bitand: 2, bitor: 3, bitxor: 5, div: 2, lshift: 8,
  mod: 2, mult: 6, rshift: 4, srshift: 4, sub: 2 };
const stored = new Map([
  ...Object.entries(values).map(([key,value]) => [root + arithmetic + key + ".js", value]),
  [root + logical("and"), 2], [root + logical("or"), 2], [root + logical("nullish"), 1],
]);
const updates = [
  "postfix-decrement/S11.3.2", "postfix-increment/S11.3.1",
  "prefix-decrement/S11.4.5", "prefix-increment/S11.4.4",
].map(name => root + name + "_A6_T3.js");

export const keyProfile = path => stored.has(path) ? "compoundAccess"
  : updates.includes(path) ? "updateAccess" : undefined;

export const keyDiagnostics = {
  compoundAccess: "ToPropertyKey(prop) is performed once Expected SameValue(«2», «1») to be true",
  updateAccess: "Expected true but got false",
};

export function keyFiles(profile) {
  assert.ok(Object.hasOwn(keyDiagnostics, profile));
  return (profile === "compoundAccess" ? [...stored.keys()] : [...updates]).sort();
}

export function validateKeyDifference(row, profile) {
  const { path } = row;
  assert.ok(Object.hasOwn(keyDiagnostics, profile));
  assert.equal(keyProfile(path), profile, path);
  assert.deepEqual([row.phase, row.type, row.flags, row.modes],
    ["positive", null, [], ["sloppy","strict"]], path);
  const features = path.includes("/logical-assignment/") ? ["logical-assignment-operators"] : [];
  assert.deepEqual([row.features, row.includes, row.harness], [features, [], ["assert.js","sta.js"]], path);
}

export function observeKeyDifference(row, source, profile, fresh) {
  validateKeyDifference(row, profile);
  const { path } = row;
  const counted = profile === "compoundAccess";
  for (const mode of row.modes) {
    const ctx = fresh(), seen = [], expected = ctx.Test262Error;
    const watcher = {
      apply(fn, self, args) {
        seen.push(counted ? [args[0],args[1]] : [args[0],ctx.propKeyEvaluated]);
        return Reflect.apply(fn, self, args);
      },
    };
    if (counted) ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, watcher);
    else ctx.assert = new Proxy(ctx.assert, watcher);
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(text, { filename: path });
    const label = path + " in " + mode;
    assert.throws(() => script.runInContext(ctx, { timeout: 1000 }),
      e => e?.constructor === expected && e instanceof expected && e.message === keyDiagnostics[profile],
      "unexpected engine change for " + label);
    if (counted) {
      assert.deepEqual(seen, [[2,1]], label);
      assert.equal(ctx.count, 2, label);
      assert.deepEqual(Reflect.ownKeys(ctx.base), ["p"], label);
      assert.equal(ctx.base.p, stored.get(path), label);
    } else {
      assert.deepEqual(seen, [[true,false],[false,true]], label);
      assert.equal(ctx.propKeyEvaluated, true, label);
      assert.deepEqual(Reflect.ownKeys(ctx.base), [], label);
    }
  }
  return row.modes.length;
}
