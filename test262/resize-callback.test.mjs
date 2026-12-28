import test from "node:test";
import assert from "node:assert/strict";
import { callbackPlan, observeCallbacks } from "./resize-callback.mjs";

test("growth does not extend the initial callback range", () => {
  assert.deepEqual(callbackPlan("map",true).map(s=>s.calls),
    [[0,2,4,6],[4,6],[0,2,4,6],[4,6]]);
});

test("missing typed array indices are skipped or read according to the method", () => {
  assert.deepEqual(callbackPlan("map",false).map(s=>s.calls), [[0,2],[4],[0,2,4],[4]]);
  assert.deepEqual(callbackPlan("find",false).map(s=>s.calls),
    [[0,2,undefined,undefined],[4,undefined],[0,2,4,undefined],[4,undefined]]);
  assert.deepEqual(callbackPlan("reduceRight",false)[3].calls,[6,2,0]);
  assert.deepEqual(callbackPlan("findLastIndex",false)[3].calls,[6,undefined,2,0]);
});

test("a missed or early resize cannot produce a receipt", () => {
  class Buffer extends ArrayBuffer {}
  Buffer.prototype.resize = ArrayBuffer.prototype.resize;
  const ctx = {
    ArrayBuffer:Buffer,
    CreateRabForTest(C) {
      const b = new Buffer(4,{maxByteLength:8});
      new C(b).set([0,2,4,6]);
      return b;
    },
    CollectValuesAndResize(n,values,b) { values.push(n); b.resize(3); return true; },
    ToNumbers() { return []; }
  };
  const finish = observeCallbacks(ctx,"prototype/map/resizable-buffer-shrink-mid-iteration.js",[Uint8Array]);
  assert.throws(finish);
  const b = ctx.CreateRabForTest(Uint8Array);
  assert.throws(()=>ctx.CollectValuesAndResize(0,[],b,2,3));
  assert.throws(finish);
});
