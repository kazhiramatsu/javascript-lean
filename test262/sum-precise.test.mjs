import { test } from "node:test";
import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";
import { sumPath, sumPaths, validateSum, sumFailure, observeSum } from "./sum-precise.mjs";

const row = {
  path: "test/built-ins/Math/sumPrecise/name.js",
  sha256: "f0bffa4290adeb3eaa170adfc78514e052977186ea88a79622ab774a59ef3ce7",
  phase:"positive", type:null, flags:[], features:["Math.sumPrecise"], includes:["propertyHelper.js"],
  harness:["assert.js","sta.js","propertyHelper.js"], modes:["sloppy","strict"],
};

test("the missing sum method is restricted to its original metadata scripts", () => {
  validateSum(row);
  assert.deepEqual(sumPaths,[...new Set(sumPaths)].sort());
  assert.equal(sumPaths.length,3);
  assert.ok(sumPath(row.path));
  for (const change of [{modes:["strict"]},{flags:["onlyStrict"]},{includes:[]},{harness:[]},
    {features:[]},{sha256:"0".repeat(64)},{path:sumPaths[0]},{path:row.path + "2"}]) {
    assert.throws(() => validateSum({...row,...change}));
  }
  let opened = false;
  assert.throws(() => observeSum(row,"",() => { opened = true; }),
    e => e.code === "ERR_ASSERTION" && e.expected === row.sha256 && e.actual !== row.sha256);
  assert.equal(opened,false);
});

test("sum observations require the missing method and the correct realm's specific error", () => {
  const ctx = createContext({});
  const run = s => new Script(s).runInContext(ctx,{timeout:1000});
  run("delete Math.sumPrecise; class Test262Error extends Error {}");
  const absent = () => run('Object.getOwnPropertyDescriptor(Math.sumPrecise,"name")');
  const missing = () => run('throw new Test262Error("sumPrecise should be an own property")');
  sumFailure(ctx,absent,"name");
  sumFailure(ctx,missing,"sumPrecise");
  for (const fail of [missing,() => {},() => run('throw new TypeError("unrelated")'),
    () => { throw new TypeError("Cannot convert undefined or null to object"); }]) {
    assert.throws(() => sumFailure(ctx,fail,"name"));
  }
  run("Math.sumPrecise = undefined");
  assert.throws(() => sumFailure(ctx,absent,"name"));
});
