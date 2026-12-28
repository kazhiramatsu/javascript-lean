import assert from "node:assert/strict";
import test from "node:test";
import { createContext, Script } from "node:vm";
import { copyMetadata, copyProfile, monitorCopy } from "./iterator-copy.mjs";

const path = "test/built-ins/Array/fromAsync/asyncitems-array-mutate.js";
const includes = ["asyncHelpers.js","compareArray.js"];
const row = { path, flags:["async"], phase:"positive", type:null, modes:["sloppy","strict"],
  features:["Array.fromAsync"], includes, harness:["assert.js","sta.js","doneprintHandle.js",...includes],
  sha256:"8ff01ea754d7947bcd471c5903e68c1357d260330217a52c64e3c9ada2dc1e54" };

test("copy profiles fix the helper order, authenticated input and both Script modes", () => {
  const name = copyProfile(path);
  assert.equal(name,"asyncIteratorCopy");
  assert.equal(copyProfile(path.replace("asyncitems-array-mutate","non-iterable-input")),"asyncIteratorCopyValues");
  assert.equal(copyProfile("test/a/"+path),undefined);
  copyMetadata(row,name);
  assert.throws(() => copyMetadata(row,name,"// changed"));
  assert.throws(() => copyMetadata(row,"asyncIteratorCopyValues"));
  for (const fields of [{includes:[...includes].reverse()},{modes:["strict"]},
      {harness:row.harness.slice(1)},{sha256:"0".repeat(64)},{flags:[]}]) {
    assert.throws(() => copyMetadata({...row,...fields},name));
  }
});

function observe(select, update = "source[0] = 7; source[1] = 8;") {
  const ctx = createContext({}, { microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false} });
  const execute = text => new Script(text).runInContext(ctx,{timeout:1000});
  execute(`
    function asyncTest(f) { f().then(() => $DONE(), err => $DONE(err)) }
    function $DONE() {}
    var assert = { compareArray() {} };
  `);
  const verify = monitorCopy(ctx,path);
  const value = execute(`
    asyncTest(async () => {
      const source = [1,2,3];
      const pending = Array.fromAsync(source);
      ${update}
      const result = await pending;
      assert.compareArray(${select}, [1,8,3]);
    });
  `);
  verify(value);
}

test("the first synchronous read precedes the edits and the result belongs to the returned promise", () => {
  observe("result");
  assert.throws(() => observe("result.slice()"));
  assert.throws(() => observe("result","source[1] = 8;"));
});
