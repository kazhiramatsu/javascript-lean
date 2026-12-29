import assert from "node:assert/strict";
import { test } from "node:test";
import { iteratorPowerProfile, observeIteratorPower, validateIteratorPower } from "./iterator-power.mjs";

const row = {
  path:"test/staging/sm/Iterator/prototype/map/call-next-on-iterator-while-iterating.js",
  sha256:"be1c8fe530c654c9789c7cbbcc57166c4822323e9d00ed5ae5b161c7af20278e",
  phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["iterator-helpers"],
  includes:[],harness:["assert.js","sta.js"]
};

test("the iterator power diagnostic is restricted to the pinned source and modes",() => {
  assert.equal(iteratorPowerProfile,"iteratorPower");
  validateIteratorPower(row,iteratorPowerProfile);
  for (const change of [{path:row.path + ".extra"},{sha256:"0".repeat(64)},{phase:"negative"},
    {type:"SyntaxError"},{flags:["onlyStrict"]},{modes:["strict"]},{features:[]},
    {includes:["compareArray.js"]},{harness:["assert.js"]}]) {
    assert.throws(() => validateIteratorPower({...row,...change},iteratorPowerProfile),assert.AssertionError);
  }
  assert.throws(() => validateIteratorPower(row,"iteratorMapped"),assert.AssertionError);
});

test("the iterator power observer rejects replaced source bytes and duplicates before evaluation",() => {
  const entry = {row,profile:iteratorPowerProfile,source:"void 0;"};
  assert.equal(observeIteratorPower([],new Map()),0);
  assert.throws(() => observeIteratorPower([entry],new Map()),assert.AssertionError);
  assert.throws(() => observeIteratorPower([entry,entry],new Map()),/duplicate iterator power/);
});
