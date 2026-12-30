import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

import { factoryRoster } from "./typed-callback.mjs";

const cases = new Map([
  ["test/harness/testTypedArray-conversions.js",{"sha256":"7761e97233ff73f75a5f43f15dc49177255b7048c310191ff1091cc8733817fe","kind":"fill","probes":2,"profile":"harnessTyped","visits":[9,10]}],
]);

export function requireTypedHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("testTypedArray.js")),
    "5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0");
}

function prepare(ctx,{path},_mode,spec) {
  const roster = factoryRoster(ctx,false,true);
  assert.ok(spec.visits.includes(roster.length),path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.callCount,roster.length,path);
    assert.deepEqual([...ctx.bcv.values],[127],path);
    const columns = ["Int8","Uint8","Uint8Clamped","Int16","Uint16","Int32","Uint32","Float16","Float32","Float64"];
    assert.deepEqual(Object.keys(ctx.bcv.expected),columns,path);
    for (const key of columns) assert.deepEqual([...ctx.bcv.expected[key]],[127],path);
  };
}
export const harnessTyped = makeObserver(cases,prepare);

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessTyped(ctx,script,path) {
  const spec = cases.get(path);
  const finish = prepare(ctx,{path},null,spec);
  const sequence = factoryRoster(ctx,false,true);
  const seen = new Set(), buffers = new Set(), restore = [];
  let active, used=false, count=0;
  try {
    restore.push(intercept(ctx.TypedArray.prototype,"fill",(fill,sample,args) => {
      assert.ok(active,path);
      assert.equal(active.sample,undefined,path);
      assert.equal(Object.getPrototypeOf(sample),active.ctor.prototype,path);
      assert.equal(sample.length,1,path);
      assert.equal(sample.byteLength,active.ctor.BYTES_PER_ELEMENT,path);
      assert.equal(sample.byteOffset,0,path);
      assert.equal(seen.has(sample),false,path);
      assert.equal(buffers.has(sample.buffer),false,path);
      seen.add(sample);
      buffers.add(sample.buffer);
      assert.equal(sample[0],0,path);
      assert.deepEqual([...args],[127],path);
      assert.equal(Reflect.apply(fill,sample,args),sample,path);
      assert.equal(sample[0],127,path);
      active.sample=sample;
      return sample;
    }));
    restore.push(intercept(ctx.assert,"sameValue",(same,self,args) => {
      assert.ok(active?.sample,path);
      assert.equal(self,ctx.assert,path);
      active.checks.push([...args]);
      return Reflect.apply(same,self,args);
    }));
    restore.push(intercept(ctx,"testTypedArrayConversions",(helper,self,args) => {
      assert.equal(used,false,path);
      used=true;
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.bcv,path);
      const wrapped = new Proxy(args[1],{apply(fn,thisArg,values) {
        const {ctor} = sequence[count];
        assert.equal(values.length,4,path);
        assert.equal(values[0],ctor,path);
        assert.deepEqual([...values].slice(1),[127,127,0],path);
        assert.equal(ctx.callCount,count,path);
        active={ctor,checks:[]};
        const ret = Reflect.apply(fn,thisArg,values);
        assert.equal(ret,undefined,path);
        assert.equal(ctx.callCount,++count,path);
        assert.deepEqual(active.checks,[[0,0],[127,127]],path);
        active=undefined;
        return ret;
      }});
      return Reflect.apply(helper,self,[args[0],wrapped]);
    }));
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.equal(used,true,path);
    assert.equal(count,sequence.length,path);
    assert.equal(seen.size,count,path);
    assert.equal(buffers.size,count,path);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
