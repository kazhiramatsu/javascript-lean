import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Math/abs/absolute-value.js",{"sha256":"3db02f9a237e589409d426e7ae4f36f7146c81374927d1bba2ccab7f953ac0f8","kind":"abs","probes":8,"profile":"mathScalar"}],
  ["test/built-ins/Math/imul/results.js",{"sha256":"ed9764c36db912dd2285c1293d84ec966c214556294c55ec014f3689268b3d7e","kind":"imul","probes":34,"profile":"mathScalar"}],
  ["test/built-ins/Math/trunc/Math.trunc_NegDecimal.js",{"sha256":"67270d44d042fee9f87daae7ba8aa54a8ec1b07c35b4efef2eb2d3b10c38b56a","kind":"trunc","probes":1,"profile":"mathScalar"}],
  ["test/built-ins/Math/trunc/Math.trunc_PosDecimal.js",{"sha256":"071601a084d4e87ca984e5d5da230707c449a93f7463b6045bb2ff217bc3d033","kind":"trunc","probes":1,"profile":"mathScalar"}],
]);

const profile = "mathScalar";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


function oracle(kind,[x,y]) {
  if (kind==="abs") return x < 0 || Object.is(x,-0) ? -x : x;
  if (kind==="trunc") return x < 0 || Object.is(x,-0) ? Math.ceil(x) : Math.floor(x);
  assert.equal(kind,"imul");
  const word=v=>BigInt.asUintN(32,BigInt(Math.trunc(v)));
  return Number(BigInt.asIntN(32,word(x)*word(y)));
}

function capture(ctx,path,{kind,probes},instrument) {
  const math=ctx.Math;
  let calls=0,checks=0,expected;
  if (instrument) {
    track(math,kind,(fn,self,args)=>{
      assert.equal(self,math,path);
      assert.equal(args.length,kind==="imul"?2:1,path);
      assert.equal(calls,checks,path);
      assert.ok(calls<probes,path);
      for (const arg of args) assert.ok(Number.isFinite(arg),path);
      expected=oracle(kind,args);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,expected,path);
      calls++;
      return result;
    });
    track(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(calls,checks+1,path);
      const withMessage=kind!=="imul" || checks<5;
      assert.equal(args.length,withMessage?3:2,path);
      if (withMessage) assert.equal(typeof args[2],"string",path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      checks++;
      return Reflect.apply(fn,self,args);
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    if (instrument) {
      assert.equal(checks,probes,path);
      assert.equal(calls,probes,path);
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

export const mathScalar = makeObserver(cases,monitor);
