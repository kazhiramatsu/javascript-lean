import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/types/number/8.5.1.js",{"sha256":"1722ea5ba175e089d99f5af37abf04d90112f8083a049b886f1d13f8af2e7e24","profile":"gradualUnderflow","kind":"underflow","probes":0}],
]);

const profiles = new Map([["gradualUnderflow",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const expected = Array.from({length:1076},(_,i) => {
  const k = 1074 - i;
  return k < 0 ? 0n : k < 52 ? 1n << BigInt(k) : BigInt(k - 51) << 52n;
});

function checkBits(x,i,path) {
  assert.equal(typeof x,"number",path);
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0,x,false);
  assert.equal(view.getBigUint64(0,false),expected[i],path);
}

// The untouched realm checks every final descriptor. A supplementary
// run observes the ordered sets and gets on its own fresh array.
function watchArray(ctx,path) {
  const original = ctx.Array;
  const proto = original.prototype;
  const finish = noFailure(ctx,path);
  const reads = [1075,1074];
  for (let i=1074;i>0;i--) reads.push(i,i-1,i);
  let holder, list, writes = 0, seen = 0;
  const ctor = new Proxy(original,{
    construct(target,args,newTarget) {
      assert.equal(target,original,path);
      assert.equal(newTarget,ctor,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],1076,path);
      assert.equal(holder,undefined,path);
      holder = Reflect.construct(original,args,original);
      assert.equal(Object.getPrototypeOf(holder),proto,path);
      assert.equal(Reflect.ownKeys(holder).length,1,path);
      assert.equal(holder.length,1076,path);
      list = new Proxy(holder,{
        set(a,key,value,receiver) {
          assert.equal(receiver,list,path);
          assert.equal(seen,0,path);
          assert.ok(writes < 1076,path);
          assert.equal(key,String(writes),path);
          assert.equal(Object.hasOwn(a,key),false,path);
          checkBits(value,writes++,path);
          const success = Reflect.set(a,key,value,receiver);
          assert.equal(success,true,path);
          assert.equal(a.length,1076,path);
          return success;
        },
        get(a,key,receiver) {
          assert.equal(receiver,list,path);
          assert.equal(writes,1076,path);
          assert.ok(seen < reads.length,path);
          const index = reads[seen++];
          assert.equal(key,String(index),path);
          const value = Reflect.get(a,key,receiver);
          checkBits(value,index,path);
          return value;
        },
      });
      return list;
    },
  });
  ctx.Array = ctor;
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(ctx.floatValues,list,path);
    assert.equal(writes,1076,path);
    assert.equal(seen,3224,path);
    assert.equal(ctx.power,1076,path);
    assert.equal(ctx.index,0,path);
    assert.ok(Object.is(ctx.value,0),path);
  };
}

export const gradualUnderflow = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const { path } = row;
  const original = ctx.Array;
  const proto = original.prototype;
  const finish = noFailure(ctx,path);
  const names = ["floatValues","value","power","index"];
  bindings(ctx,path,names,new Map());
  return output => {
    assert.equal(output,undefined,path);
    finish();
    assert.equal(ctx.Array,original,path);
    assert.equal(ctx.Infinity,Infinity,path);
    const data = ctx.floatValues;
    bindings(ctx,path,names,new Map([
      ["floatValues",data],["value",0],["power",1076],["index",0],
    ]));
    assert.ok(Array.isArray(data),path);
    assert.equal(Object.getPrototypeOf(data),proto,path);
    assert.equal(Reflect.ownKeys(data).length,1077,path);
    const length = Object.getOwnPropertyDescriptor(data,"length");
    assert.equal(length.value,1076,path);
    assert.ok(length.writable && !length.configurable && !length.enumerable,path);
    for (let i=0;i<1076;i++) {
      const d = Object.getOwnPropertyDescriptor(data,i);
      assert.ok(d && d.writable && d.enumerable && d.configurable,path);
      checkBits(d.value,i,path);
    }
    trace(row,mode,spec,source,t => watchArray(t,path));
  };
});
