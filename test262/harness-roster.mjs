import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

import { factoryRoster } from "./typed-callback.mjs";

const cases = new Map([
  ["test/harness/testTypedArray.js",{"sha256":"7660d2856004de1eafa7686c99a5e29cf204cbaaf06b000c427959555f006095","kind":"order","probes":4,"profile":"harnessRoster","visits":[9,10]}],
]);

export function requireRosterHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("compareArray.js")),
    "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
  assert.equal(sha256(harness.get("testTypedArray.js")),
    "5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0");
}

function schedule(ctx) {
  const calls = factoryRoster(ctx,false,false,true);
  if (ctx.makeImmutableArrayBuffer) {
    for (const ctor of ctx.typedArrayConstructors)
      calls.push({ctor,name:"bound makeImmutableArrayBuffer"});
  }
  return calls;
}
function prepare(ctx,{path},_mode,spec) {
  const calls = schedule(ctx);
  const ctors = [...ctx.typedArrayConstructors];
  const per = ctx.typedArrayCtorArgFactories.length;
  assert.ok(spec.visits.includes(ctors.length),path);
  assert.ok(per>=4 && per<=9,path);
  assert.equal(calls.length,per * ctors.length,path);
  assert.equal(ctx.TypedArray,Object.getPrototypeOf(ctx.Int8Array),path);
  assert.equal(ctx.TypedArray,Object.getPrototypeOf(ctx.Uint8Array),path);
  assert.equal(typeof ctx.TypedArray,"function",path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.hasFloat16Array,ctx.Float16Array!==undefined,path);
    assert.deepEqual([...ctx.expectCtors],ctors,path);
    assert.deepEqual(Object.keys(ctx.callCounts),ctors.map(c => c.name),path);
    assert.equal(ctx.totalCallCount,calls.length,path);
    assert.equal(ctx.expectEachCallCount,per,path);
    assert.equal(ctx.i,ctors.length,path);
    assert.equal(ctx.name,ctors.at(-1).name,path);
    for (const ctor of ctors) assert.equal(ctx.callCounts[ctor.name],per,path);
  };
}
export const harnessRoster = makeObserver(cases,prepare);

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessRoster(ctx,script,path) {
  const finish = prepare(ctx,{path},null,cases.get(path));
  const calls = schedule(ctx);
  const restore = [], seen = new Set(), checks = [];
  let count=0, entered=false;
  try {
    for (const [obj,key,op] of [[ctx,"assert","truth"],[ctx.assert,"sameValue","same"],
        [ctx.assert,"compareArray","array"]]) {
      restore.push(intercept(obj,key,(fn,self,args) => {
        checks.push([op,...args]);
        return Reflect.apply(fn,self,args);
      }));
    }
    restore.push(intercept(ctx,"testWithTypedArrayConstructors",(helper,self,args) => {
      assert.equal(entered,false,path);
      entered = true;
      assert.equal(args.length,1,path);
      return Reflect.apply(helper,self,[new Proxy(args[0],{
        apply(fn,receiver,values) {
          const {ctor,name} = calls[count];
          assert.equal(values.length,2,path);
          assert.equal(values[0],ctor,path);
          assert.equal(values[1].name,name,path);
          assert.equal(seen.has(values[1]),false,path);
          seen.add(values[1]);
          const prior = ctx.callCounts[ctor.name] ?? 0;
          assert.equal(ctx.totalCallCount,count,path);
          assert.equal(Reflect.apply(fn,receiver,values),undefined,path);
          assert.equal(ctx.totalCallCount,++count,path);
          assert.equal(ctx.callCounts[ctor.name],prior+1,path);
          return undefined;
        }
      })]);
    }));
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.equal(entered,true,path);
    assert.equal(count,calls.length,path);
    const ctors = [...ctx.expectCtors];
    assert.equal(checks.length,4+ctors.length,path);
    assert.deepEqual(checks[0],["truth",true],path);
    assert.deepEqual(checks[1],["same",ctx.TypedArray,ctx.TypedArray],path);
    assert.equal(checks[2][0],"array",path);
    assert.equal(checks[2][1],ctx.typedArrayConstructors,path);
    assert.equal(checks[2][2],ctx.expectCtors,path);
    assert.equal(checks[2][3],"typedArrayConstructors",path);
    assert.deepEqual(checks[3],["truth",true,"total call count"],path);
    const per=ctx.expectEachCallCount;
    for (let i=0;i<ctors.length;i++)
      assert.deepEqual(checks[4+i],["same",per,per,ctors[i].name+" call count"],path);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
