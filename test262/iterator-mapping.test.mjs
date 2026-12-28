import assert from "node:assert/strict";
import test from "node:test";
import { fromAsyncProfile, fromAsyncMetadata } from "./iterator-from-async.mjs";
import { route } from "./check.mjs";

const includes = ["compareArray.js","asyncHelpers.js"];
const row = {
  path:"test/built-ins/Array/fromAsync/async-iterable-input-does-not-await-input.js",
  sha256:"f5e8c6fd5fe95359b5e203b49d81bd3d5180a874186b1bfa1b12f030b27ca78d",
  phase:"positive",type:null,flags:["async"],modes:["sloppy","strict"],features:["Array.fromAsync"],
  includes,harness:["assert.js","sta.js","doneprintHandle.js",...includes],
};

test("the Script preserving a Promise in next().value cannot change mapping rules", () => {
  const profile = fromAsyncProfile(row.path);
  assert.equal(profile,"asyncIteratorMapValues");
  assert.equal(fromAsyncMetadata(row,profile),true);
  route(row,profile);
  for (const key of ["asyncIteratorMap","asyncIteratorThenableValues","asyncIteratorCopyValues","asyncPromiseTry"])
    assert.throws(() => route(row,key));
  assert.throws(() => fromAsyncMetadata(row,profile,""));
  for (const patch of [{features:[]},{includes:includes.toReversed()},{modes:["strict"]},
                       {harness:row.harness.slice(1)},{path:row.path+".js"},{flags:[]}])
    assert.throws(() => fromAsyncMetadata({...row,...patch},profile));
  assert.equal(fromAsyncMetadata({...row,path:"test/language/other.js"},"asyncPromiseTry"),false);
});
