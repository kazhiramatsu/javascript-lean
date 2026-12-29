import assert from "node:assert/strict";
import test from "node:test";
import { deferredCall, deferredCallPath, validateDeferredCall, observeDeferredCall } from "./deferred-call.mjs";

const directory = "test/language/expressions/dynamic-import/";
const row = {
  path:directory+"syntax/valid/nested-if-import-defer-script-code-valid.js",
  flags:["generated"],includes:[],features:["import-defer","dynamic-import"],
  harness:["assert.js","sta.js"],modes:["sloppy","strict"],phase:"positive",type:null,
};
const profile = "dynamicDeferredLeaf";
const dependencies = [{specifier:"./empty_FIXTURE.js"}];

test("deferred syntax diagnostics require the original Script goal and graph", () => {
  assert.ok(deferredCall(profile));
  assert.ok(deferredCallPath(row.path));
  assert.equal(deferredCall("dynamicSourceObject"),false);
  assert.equal(deferredCallPath(row.path.replace("-defer-","-source-")),false);
  validateDeferredCall(row,profile,["./empty_FIXTURE.js"]);
  for (const patch of [
    {phase:"parse"}, {features:["dynamic-import"]}, {modes:["module"]},
    {flags:["generated","async"]}, {harness:[]}, {type:"SyntaxError"},
  ]) assert.throws(() => validateDeferredCall({...row,...patch},profile));
  for (const names of [[],["./other.js"],["./empty_FIXTURE.js","./empty_FIXTURE.js"]]) {
    assert.throws(() => validateDeferredCall(row,profile,names));
  }
  assert.throws(() => validateDeferredCall(row,"dynamicDeferredDormant",["./empty_FIXTURE.js"]));
});

test("a baseline syntax disagreement cannot be replaced by a different parse error", () => {
  const source = "if (true) import.defer('./empty_FIXTURE.js');";
  const item = {row,profile,dependencies,source};
  assert.equal(observeDeferredCall(item),2);
  assert.throws(() => observeDeferredCall({...item,dependencies:undefined}));
  assert.throws(() => observeDeferredCall({...item,source:"const = 1;"}));
  assert.throws(() => observeDeferredCall({...item,source:"throw new SyntaxError();"}));
});
