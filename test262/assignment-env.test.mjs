import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { environmentPaths, validateEnvironment, observeEnvironment, environmentReplay } from "./assignment-env.mjs";

const row = { path: environmentPaths[1], phase: "positive", type: null, flags: ["noStrict"],
  features: [], modes: ["sloppy"], includes: [], harness: ["assert.js","sta.js"] };

test("changed assignment environments are restricted to six non-strict inputs", () => {
  assert.equal(environmentPaths.length,6);
  for (const path of environmentPaths) validateEnvironment({ ...row,path });
  for (const patch of [{ path: row.path + ".js" },{ features: ["class"] },{ flags: [] },
    { modes: ["sloppy","strict"] },{ includes: ["propertyHelper.js"] },{ type: "ReferenceError" }]) {
    assert.throws(() => validateEnvironment({ ...row,...patch }));
  }
});

test("a second resolution has a fixed predicted value and diagnostic in the kernel", () => {
  const template = "OBSERVED_VALUE / OBSERVED_MESSAGE";
  assert.equal(environmentReplay(template,row),'.undef / "#1: scope.x === 2. Actual: undefined"');
  assert.equal(environmentReplay(template,{...row,path:environmentPaths[3]}),
    'GeneratorMeta.num 1 / "#1: innerX === undefined. Actual: 1"');
  assert.throws(() => environmentReplay(template + template,row));
  assert.throws(() => environmentReplay(template,{ ...row,path: row.path + "x" }));
});

test("the first guard and both visible effects must agree", () => {
  function tryScript(source) {
    const ctx = scriptContext();
    new Script("function Test262Error(m) { this.message=m; }").runInContext(ctx);
    return observeEnvironment(row,source,ctx);
  }
  const src = "var x=2,scope={};throw new Test262Error('#1: scope.x === 2. Actual: undefined')";
  assert.equal(tryScript(src),1);
  for (const [from,to] of [["x=2","x=0"],["scope={}","scope={x:2}"],["#1:","#2:"],
    ["new Test262Error","new Error"]]) {
    assert.throws(() => tryScript(src.replace(from,to)));
  }
});
