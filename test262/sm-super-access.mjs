import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropEvalInsideArrow.js",{"sha256":"e2ae49d9c026729ccba8f8521ef17edf98f0c81cb5955d37af7ddebb40b5cde2","kind":"arrow","probes":1,"profile":"smSuperAccess","dynamic":true}],
  ["test/staging/sm/class/superPropEvalInsideNested.js",{"sha256":"f01a8568f8996eaacd2ec541de0e1cb949ccd5f6df475889324fd9af61d37e16","kind":"blocked","probes":1,"profile":"smSuperAccess","dynamic":true}],
  ["test/staging/sm/class/superPropHeavyweightArrow.js",{"sha256":"3ab14158075a66c5809cb90571d8dd441edc5ce3694c55126e855f6f1cecc52b","kind":"sequence","probes":1,"profile":"smSuperAccess","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smSuperAccess", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smSuperAccess") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Replacing eval would change which this environment direct eval sees.
export const smSuperAccess = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  gate.requireSource(row,spec,source);
  const direct = ctx.eval, obj = ctx.Object.prototype, target = obj.toString;
  const blocked = spec.kind === "blocked";
  const checked = sameChecks(ctx,path,blocked ? [] : [[target,target]]);
  const caught = observeClassThrows(ctx,path,blocked ? [ctx.SyntaxError] : [],fn => {
    assert.equal(fn.length,0,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
    assert.equal(ctx.eval,direct,path);
  });
  return result => {
    checked();
    caught();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.equal(ctx.Object.prototype.toString,target,path);
    if (!blocked) {
      const cls = new Script("foo").runInContext(ctx,{timeout:1000});
      const home = cls.prototype;
      assert.equal(Object.getPrototypeOf(home),obj,path);
      assert.equal(Object.hasOwn(home,"toString"),false,path);
      assert.equal(home.constructor,cls,path);
      const d = Object.getOwnPropertyDescriptor(home,"method");
      assert.equal(d.writable && d.configurable,true,path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.value.name,"method",path);
      assert.equal(Object.hasOwn(d.value,"prototype"),false,path);
    }
  };
});
