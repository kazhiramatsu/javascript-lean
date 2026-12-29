import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/random/S15.8.2.14_A1.js",{"sha256":"10d457a4bd2e065171a6e747162d096ec9f680614cfccd2baf143f2057b8fba4","kind":"range","probes":100,"profile":"mathRandom"}],
]);

const profile = "mathRandom";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


function admissible(x,path) {
  assert.equal(typeof x,"number",path);
  assert.ok(Number.isFinite(x) && x>=0 && x<1 && !Object.is(x,-0),path);
}

function capture(ctx,path,{probes},instrument) {
  let index=0,step=0,last;
  if (instrument) {
    const math=ctx.Math;
    track(math,"random",(fn,self,args)=>{
      assert.equal(self,math,path);
      assert.equal(args.length,0,path);
      assert.equal(step,0,path);
      assert.equal(ctx.i,index,path);
      assert.equal(ctx.val,last,path);
      assert.ok(index<probes,path);
      last=Reflect.apply(fn,self,args);
      admissible(last,path);
      step=1;
      return last;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(step,1,path);
      assert.equal(ctx.i,index,path);
      assert.equal(ctx.val,last,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],"number",path);
      assert.equal(args[1],"number",path);
      assert.equal(args[2],"should not produce a non-numeric value: "+last,path);
      const result=Reflect.apply(fn,self,args);
      step=2;
      return result;
    });
    track(ctx.assert,"notSameValue",(fn,self,args)=>{
      assert.equal(step,2,path);
      assert.equal(ctx.i,index,path);
      assert.equal(ctx.val,last,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],last,path);
      assert.equal(args[1],NaN,path);
      assert.equal(args[2],"should not produce NaN",path);
      const result=Reflect.apply(fn,self,args);
      index++;
      step=0;
      return result;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.i,probes,path);
    admissible(ctx.val,path);
    if (instrument) {
      assert.equal(index,probes,path);
      assert.equal(step,0,path);
      assert.equal(ctx.val,last,path);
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

export const mathRandom = makeObserver(cases,monitor);
