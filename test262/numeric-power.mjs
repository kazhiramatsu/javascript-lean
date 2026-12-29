import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/isFinite/return-true-for-valid-finite-numbers.js",{"profile":"numericPower","sha256":"7760298d0e97e190fe96fb48e8739f030b9dd512d3763326c1c1bbdc784059c7","name":"isFinite","probes":10}],
  ["test/built-ins/isNaN/return-false-not-nan-numbers.js",{"profile":"numericPower","sha256":"337eb404476fb5b2068e451416007d899850823f23e63de417df384f839cef1e","name":"isNaN","probes":12}],
]);
const profiles = new Map([["numericPower",{modes:["sloppy","strict"],flags:[]}]]);
const {verifyEval,requireSource,trace}=pinned(cases,profiles);

export function validateNumericPower(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],["assert.js","sta.js"]],row.path);
}

function capture(ctx,path,{name,probes},instrument) {
  const finite=name==="isFinite";
  const labels=["0","-0","Math.pow(2, 53)","-Math.pow(2, 53)","1","-1",
    "0.000001","-0.000001","1e42","-1e42","Infinity","-Infinity"];
  const inputs=[0,-0,9007199254740992,-9007199254740992,1,-1,0.000001,-0.000001,
    1e42,-1e42,Infinity,-Infinity];
  let checks=0,powers=0,calls=0;
  const watch=(holder,k,apply)=>{
    const d=Object.getOwnPropertyDescriptor(holder,k);
    Object.defineProperty(holder,k,{...d,value:new Proxy(d.value,{apply})});
  };
  if(instrument) {
    watch(ctx.Math,"pow",(fn,self,xs)=>{
      assert.equal(self,ctx.Math,path);
      assert.equal(checks,2+powers,path);
      assert.deepEqual([...xs],[2,53],path);
      const v=Reflect.apply(fn,self,xs);
      // Lean requires only finiteness. The pinned engine check is deliberately stronger.
      assert.ok(Number.isFinite(v),path);
      assert.equal(v,9007199254740992,path);
      powers++;
      return v;
    });
    watch(ctx,name,(fn,self,xs)=>{
      assert.equal(calls,checks,path);
      assert.ok(calls<probes,path);
      assert.equal(powers,Math.max(0,Math.min(2,calls-1)),path);
      assert.deepEqual([...xs],[inputs[calls++]],path);
      const v=Reflect.apply(fn,self,xs);
      assert.equal(v,finite,path);
      return v;
    });
  }
  watch(ctx.assert,"sameValue",(fn,self,xs)=>{
    assert.equal(self,ctx.assert,path);
    assert.ok(checks<probes,path);
    if(instrument) assert.equal(calls,checks+1,path);
    assert.deepEqual([...xs],[finite,finite,labels[checks++]],path);
    return Reflect.apply(fn,self,xs);
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,probes,path);
    if(instrument) {
      assert.equal(powers,2,path);
      assert.equal(calls,probes,path);
    }
  };
}

export function observeNumericPower({row,source,profile},harness) {
  validateNumericPower(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const spec=cases.get(row.path);
  requireSource(row,spec,source);
  for(const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,false));
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,true));
  }
  return row.modes.length;
}
