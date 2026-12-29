import { test } from "node:test";
import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";
import { sumPath, sumPaths, sumConstructor, validateSum, sumFailure, observeSum } from "./sum-precise.mjs";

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

test("the constructor probe observes a missing value in both modes", () => {
  const sample={...row,path:sumConstructor,
    sha256:"0e2aea794f8c787bdba177d325b1224bf88ff51bd5b5bad083fbd9c9232bd508",
    features:["Reflect.construct","Math.sumPrecise"],includes:["isConstructor.js"],
    harness:["assert.js","sta.js","isConstructor.js"]};
  const profile="methodConstructors";
  validateSum(sample,profile);
  assert.ok(sumPath(sample.path));
  assert.throws(()=>validateSum(sample));
  assert.throws(()=>validateSum(row,profile));
  for (const patch of [{modes:["sloppy"]},{features:["Math.sumPrecise"]},{includes:[]},
      {harness:row.harness},{flags:["onlyStrict"]},{sha256:row.sha256},{path:row.path}])
    assert.throws(()=>validateSum({...sample,...patch},profile));
  const ctx=createContext({});
  const run=s=>new Script(s).runInContext(ctx,{timeout:1000});
  run("delete Math.sumPrecise; class Test262Error extends Error {}");
  const message="isConstructor invoked with a non-function value";
  const missing=()=>run('throw new Test262Error("'+message+'")');
  sumFailure(ctx,missing,"isConstructor");
  for (const fail of [()=>run('throw new Test262Error("wrong")'),
      ()=>run('throw new TypeError("'+message+'")'),()=>{throw new Error(message);},()=>{}])
    assert.throws(()=>sumFailure(ctx,fail,"isConstructor"));
  run("Math.sumPrecise=undefined");
  assert.throws(()=>sumFailure(ctx,missing,"isConstructor"));
});
