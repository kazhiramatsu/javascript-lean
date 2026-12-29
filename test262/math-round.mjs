import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/round/S15.8.2.15_A6.js",{"sha256":"beb387d0b89a442016df752bc514dc010ee22998bf40f8a7c4c5682a6f78ee0e","kind":"boundary","probes":1997,"profile":"mathRound"}],
]);

const profile = "mathRound";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


function sample(k) {
  const i=k<1001?k:996-k;
  const x=i===-5?-0.500000000000001:i/10;
  // Ties go toward positive infinity. The first descending input is
  // slightly less than -0.5, whereas -0.5 itself would round to -0.
  const y=i===-5?-1:i>=0?Number(BigInt(i+5)/10n):-Number(BigInt(-i+4)/10n);
  return {i,x,y};
}

function capture(ctx,path,{probes},instrument) {
  const math=ctx.Math;
  let calls=0,checks=0;
  if (instrument) {
    for (const key of ["round","floor"]) track(math,key,(fn,self,args)=>{
      const {i,x,y}=sample(checks);
      assert.ok(checks<probes,path);
      assert.equal(ctx.i,i,path);
      assert.equal(ctx.x,x,path);
      assert.equal(self,math,path);
      assert.equal(calls,2*checks+(key==="round"?0:1),path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],key==="round"?x:x+0.5,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,y,path);
      calls++;
      return result;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      const {y}=sample(checks);
      assert.equal(calls,2*(checks+1),path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],y,path);
      assert.equal(args[1],y,path);
      checks++;
      return Reflect.apply(fn,self,args);
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.i,-1001,path);
    assert.equal(ctx.x,-100,path);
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

export const mathRound = makeObserver(cases,monitor);
