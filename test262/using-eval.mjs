// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { observeUsingError } from "./using-constant.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/syntax/await-using-not-allowed-at-top-level-of-eval.js",["bf70399a03f3fc28aea4e845052e30ae8cc786bd86bf6b39c00cff0fa48ec0bf",true]],
  ["test/language/statements/using/syntax/using-not-allowed-at-top-level-of-eval.js",["0995eaac2a591bbc087218dd27b2e7b9dd608fb1a3b0f2cb378f48099c308066",false]],
]);

export function usingEvalSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingEvalAsync" : "usingEval";
}

export function usingEvalStrings(path,source,profile) {
  if (profile !== "usingEval" && profile !== "usingEvalAsync") return false;
  assert.equal(usingEvalSite(path),profile,path);
  assert.equal(sha256(source),scripts.get(path)[0],path);
  return true;
}

export function usingEvalMetadata(row,profile) {
  assert.equal(usingEvalSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  assert.deepEqual(row.includes,async ? ["asyncHelpers.js"] : [],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] :
    ["assert.js","sta.js"],row.path);
  return true;
}


const globals = new Script("({syntax:SyntaxError, evaluate:eval, hasX:Object.hasOwn(globalThis,'x')})");

export function monitorUsingEval(ctx,path,profile) {
  assert.equal(usingEvalSite(path),profile,path);
  const [,async] = scripts.get(path);
  const realm = globals.runInContext(ctx,{timeout:1000});
  assert.equal(realm.hasX,false,path);
  // Wrapping eval would destroy the direct-reference semantics.
  const {state,verify} = observeUsingError(ctx,path,async,realm.syntax);
  return result => {
    const expected = verify(result);
    assert.deepEqual(state.log,expected,path);
    const after = globals.runInContext(ctx,{timeout:1000});
    assert.equal(after.hasX,false,path);
    assert.equal(after.evaluate,realm.evaluate,path);
    assert.equal(after.syntax,realm.syntax,path);
    assert.equal(state.assertions[0].error instanceof realm.syntax,true,path);
  };
}
