import test from "node:test";
import assert from "node:assert/strict";
import { evalResult, verifyEval } from "./eval-result.mjs";
import { forOfPlan } from "./for-of.mjs";
import { scriptContext } from "./realm.mjs";
import { Script } from "node:vm";

test("eval on a boxed string returns the same object on both paths", () => {
  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  const result = new Script(`{
    const value = new String("throw 7");
    eval(value) === value && (0,eval)(value) === value;
  }`).runInContext(ctx,{timeout:1000});
  assert.equal(result,true);
});

test("VM permission for eval identity checks still requires the pinned Script and helpers", () => {
  const identity = evalResult.paths.filter(path => evalResult.get(path).identity);
  assert.equal(identity.length,4);
  for (const path of identity) {
    const spec = evalResult.get(path);
    assert.equal(spec.dynamic,true);
    const row = {path,sha256:spec.sha256,flags:[],includes:[],phase:"positive",type:null,
      modes:["sloppy","strict"],harness:["assert.js","sta.js"]};
    const helpers = new Map([["assert.js",""],["sta.js",""]]);
    assert.throws(() => verifyEval(row,"evalResult",helpers));
    assert.throws(() => forOfPlan(row,"eval(1)","evalResult",helpers));
    assert.throws(() => verifyEval({...row,flags:["noStrict"]},"evalResult",helpers));
  }
});
