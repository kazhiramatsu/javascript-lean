import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { environmentFiles, environmentProfile, environmentPaths, validateEnvironment, observeEnvironment, environmentReplay } from "./assignment-env.mjs";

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
  const shadow = { ...row,path:"test/language/expressions/compound-assignment/S11.13.2_A6.1_T1.js" };
  assert.equal(environmentReplay(template,shadow,"compoundEnv"),'GeneratorMeta.num 12 / "#1: innerX === 2. Actual: 12"');
  assert.throws(() => environmentReplay(template,shadow,"updateEnv"));
  assert.throws(() => environmentReplay(template + template,row));
  assert.throws(() => environmentReplay(template,{ ...row,path: row.path + "x" }));
});

test("a changed reference is reserved for its exact operator family", () => {
  assert.deepEqual(environmentFiles("assignmentEnv"),environmentPaths);
  for (const [profile,count] of [["compoundEnv",44],["updateEnv",12]]) {
    const paths = environmentFiles(profile);
    assert.equal(paths.length,count);
    for (const path of paths) {
      assert.equal(environmentProfile(path),profile);
      validateEnvironment({...row,path},profile);
      assert.throws(() => validateEnvironment({...row,path},"assignmentEnv"));
      assert.throws(() => validateEnvironment({...row,path,flags:["onlyStrict"]},profile));
    }
  }
});

test("a compound assignment must leave its actual computed value on the outer object", () => {
  const path = "test/language/expressions/compound-assignment/S11.13.2_A5.1_T3.js";
  const run = value => {
    const ctx = scriptContext();
    new Script("function Test262Error(m) { this.message=m; }").runInContext(ctx);
    const source = "var innerScope={},outerScope={x:" + value + "};" +
      "throw new Test262Error('#1: innerScope.x === 6. Actual: undefined')";
    return observeEnvironment({...row,path},source,ctx,"compoundEnv");
  };
  assert.equal(run(6),1);
  assert.throws(() => run(2));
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
