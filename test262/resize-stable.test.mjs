import test from "node:test";
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { schedule, block, observeStable } from "./resize-stable.mjs";

test("repeated probes retain receiver identity and the selected numeric kind", () => {
  assert.deepEqual(schedule("some",1),[0,1,3,2,2]);
  assert.deepEqual(schedule("reduceRight",1),[0,1,2]);
  assert.deepEqual(schedule("map",6),[0,1,2,3]);
  assert.deepEqual(block("findLast",6,true),[0n,0n,0n,0n,2n,4n]);
  assert.deepEqual(block("filter",3,false),[0,1,2]);
});

function observe(body) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const finish = observeStable(ctx,"test/map/resizable-buffer.js",[ctx.Uint8Array]);
  new Script(`
    const b = new ArrayBuffer(4,{maxByteLength:8});
    const view = new Uint8Array(b,0,4);
    const write = new Uint8Array(b);
    write.set([0,2,4,6]);
    const map = (v, f) => Array.prototype.map.call(v,f);
    ${body}
  `).runInContext(ctx,{timeout:1000});
  finish();
}

test("an early resize, a wrong callback or a missing suffix cannot pass", () => {
  assert.throws(() => observe("b.resize(3)"),{code:"ERR_ASSERTION"});
  assert.throws(() => observe("map(view,n=>n)"),{code:"ERR_ASSERTION"});
  assert.throws(() => observe("map(view,n=>n+1)"),{code:"ERR_ASSERTION"});
  assert.throws(() => observe("map(view,n=>n+1);map(view,n=>n+1)"),{code:"ERR_ASSERTION"});
});
