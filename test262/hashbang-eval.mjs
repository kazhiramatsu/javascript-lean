import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/comments/hashbang/eval-indirect.js",{"sha256":"5722becf202d160b3dc744566af9a4eedce84789100a3706876397c320869705","kind":"indirect","probes":3,"profile":"hashbangEval","dynamic":true}],
  ["test/language/comments/hashbang/eval.js",{"sha256":"f836abecfb7637b0fe01133d79f527964ea6e1f1ebce2883da1463e987d959f2","kind":"direct","probes":3,"profile":"hashbangEval","dynamic":true}],
  ["test/language/comments/hashbang/no-line-separator.js",{"sha256":"3fe34c780c8b8a7587c59e77961a320be0f1293a119278370cbfe119b9dc438b","kind":"end","probes":1,"profile":"hashbangEval","dynamic":true}],
]);

const profiles = new Map([
  ["hashbangEval",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const { path } = row;
  const initial = Reflect.ownKeys(ctx);
  const original = ctx.eval;
  const noError = noFailure(ctx,path);
  const checks = [[undefined,undefined]];
  if (spec.kind !== "end") checks.push([1,1],[undefined,undefined]);
  assert.equal(checks.length,spec.probes,path);
  const compare = sameChecks(ctx,path,checks);
  return result => {
    compare();
    noError();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,original,path);
    assert.deepEqual(Reflect.ownKeys(ctx),initial,path);
  };
}
export const hashbangEval = makeObserver(cases,monitor);
