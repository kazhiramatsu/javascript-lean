import test from "node:test";
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { schedule, block, locate, observeStable } from "./resize-stable.mjs";

test("repeated probes retain receiver identity and the selected numeric kind", () => {
  assert.deepEqual(schedule("some",1),[0,1,3,2,2]);
  assert.deepEqual(schedule("reduceRight",1),[0,1,2]);
  assert.deepEqual(schedule("map",6),[0,1,2,3]);
  assert.deepEqual(block("findLast",6,true),[0n,0n,0n,0n,2n,4n]);
  assert.deepEqual(block("filter",3,false),[0,1,2]);
});

test("offsets, absent elements and type differences survive a resize", () => {
  const values = block("indexOf",6,true);
  assert.deepEqual(values,[0n,0n,1n,1n,2n,2n]);
  assert.equal(locate("indexOf",values,[1n,-3]),3);
  assert.equal(locate("lastIndexOf",values,[1n,-4]),2);
  assert.equal(locate("lastIndexOf",values,[0n,-7]),-1);
  assert.equal(locate("includes",values,[1]),false);
  assert.equal(locate("includes",[],[undefined]),false);
  assert.equal(locate("join",values,[]),"0,0,1,1,2,2");
  assert.equal(locate("join",[],[]),"");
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
