import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";
import { observePredicates } from "./sm-strict-writes.mjs";

const cases = new Map([
  ["test/staging/sm/strict/eval-variable-environment.js",{"sha256":"c2961c3f9d1a4124cefd41f94bae06d78d5d56b56e50a052ecc8748de7ea2f98","kind":"variables","probes":8,"profile":"smStrictEval","dynamic":true}],
]);

const rows = [
  {"code":"eval('var x = 2; typeof x');","loose":"number","strict":"number"},
  {"code":"eval('\"use strict\"; var x = 2; typeof x');","loose":"number","strict":"number"},
  {"code":"eval('var x = 2;'); typeof x","loose":"number","strict":"undefined"},
  {"code":"eval('\"use strict\"; var x = 2;'); typeof x","loose":"undefined","strict":"undefined"},
  {"code":"eval('\"use strict\"; var x = 2; typeof x'); typeof x","loose":"undefined","strict":"undefined"},
  {"code":"function test() {   eval('var x = 2;');   return typeof x; } test();","loose":"number","strict":"undefined"},
  {"code":"function test() {   'use strict';   eval('var x = 2;');   return typeof x; } test();","loose":"undefined","strict":"undefined"},
  {"code":"function test() {   eval('\"use strict\"; var x = 2;');   return typeof x; } test();","loose":"undefined","strict":"undefined"},
];
const gate = strictGate(cases, "smStrictEval");
export const { permitsEval, verifyEval } = gate;

export const smStrictEval = gate.observer((ctx, { path }, spec) => {
  const intrinsicEval = ctx.eval;
  const absent = () => {
    for (const name of ["x", "test"]) assert.equal(name in ctx, false, path);
  };
  absent();
  const check = observePredicates(ctx, path, rows, entry => {
    assert.equal(ctx.code, entry.code, path);
    absent();
    return () => {
      assert.equal(ctx.code, entry.code, path);
      assert.equal(ctx.eval, intrinsicEval, path);
      absent();
    };
  });
  return result => {
    check(result);
    assert.equal(rows.length, spec.probes, path);
    assert.equal(ctx.code, rows.at(-1).code, path);
    absent();
  };
});
