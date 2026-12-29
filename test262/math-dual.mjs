import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/ceil/S15.8.2.6_A7.js",{"sha256":"c53159002b96d3939ec16be1298f63bd128b1c74a53eec3088de20c1a9884885","kind":"direct","probes":2000,"profile":"mathDual"}],
  ["test/built-ins/Math/floor/S15.8.2.9_A7.js",{"sha256":"ed71b6a12b3d35d9b3e7669d4b1112c6a3f588ea6a6caff0c9060b9927cb23d6","kind":"converse","probes":2000,"profile":"mathDual"}],
]);

const profile = "mathDual";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

// Integer quotient and remainder give an independent tenths oracle.
// Preserve the sign of the input when the integer result is zero.
function integral(ceil,numerator) {
  const rem = numerator%10;
  const q = (numerator-rem)/10;
  const n = ceil ? (rem>0?q+1:q) : (rem<0?q-1:q);
  return n===0 && (numerator<0 || Object.is(numerator,-0)) ? -0 : n;
}

function capture(ctx,path,{kind,probes},instrument) {
  const math = ctx.Math, direct = kind==="direct";
  let calls=0, checks=0;
  if (instrument) {
    for (const key of ["ceil","floor"]) track(math,key,(fn,self,args)=>{
      const ceil = key==="ceil";
      assert.equal(self,math,path);
      assert.equal(calls,2*checks+(ceil?0:1),path);
      const i=checks-1000;
      assert.equal(ctx.i,i,path);
      assert.equal(ctx.x,i/10,path);
      const input = direct===ceil ? i : -i;
      assert.equal(args.length,1,path);
      assert.equal(args[0],input/10,path);
      const output = Reflect.apply(fn,self,args);
      assert.equal(output,integral(ceil,input),path);
      calls++;
      return output;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(calls,2*(checks+1),path);
      assert.equal(args.length,3,path);
      const expected = integral(direct,checks-1000);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      checks++;
      return Reflect.apply(fn,self,args);
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.i,1000,path);
    assert.equal(ctx.x,999/10,path);
    if (instrument) {
      assert.equal(checks,probes,path);
      assert.equal(calls,2*probes,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const mathDual = makeObserver(cases,monitor);
