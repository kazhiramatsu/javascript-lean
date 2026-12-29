import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/S15.1.2.3_A6.js",{"sha256":"e53e97da27a6e3b70839867b49ad6d1153bbfb58f9edbfe93c3b6a09d0f137f3","kind":"floating","probes":65526,"profile":"numericUnits","name":"parseFloat"}],
  ["test/built-ins/parseInt/S15.1.2.2_A8.js",{"sha256":"fd1f595a482b841bbf0ae02b8b80fe58ffcef9609afc4d9f4501e86b721235d9","kind":"integer","probes":65474,"profile":"numericUnitsRadix","name":"parseInt"}],
]);


const extra="decimalToHexString.js";
const helpers=new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const required={modes:["sloppy","strict"],flags:[],includes:[extra],scriptTimeoutMs:5000};
const profiles=new Map([["numericUnits",required],["numericUnitsRadix",required]]);
const gate=pinned(cases,profiles,helpers);
export const {verifyEval,permitsEval}=gate;

function capture(ctx,path,{kind,name,probes},instrument) {
  const integer=kind==="integer";
  const prefix=integer?"1Z":"0.1e1";
  const answer=integer?71:1;
  const skip=u=>(u>=48 && u<=57) || (integer && ((u>=65 && u<=90) || (u>=97 && u<=122)));
  let next=0,generated=0,parsed=0;
  function track(holder,key,apply) {
    const d=Object.getOwnPropertyDescriptor(holder,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
  }
  if (instrument) {
    track(ctx,"decimalToHexString",()=>assert.fail(path+": unexpected error formatter"));
    track(ctx.String,"fromCharCode",(fn,self,args)=>{
      while (skip(next)) next++;
      assert.ok(next<65536,path);
      assert.equal(self,ctx.String,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],next,path);
      assert.equal(ctx.index,next,path);
      assert.equal(generated,parsed,path);
      assert.equal(ctx.count,parsed,path);
      const text=Reflect.apply(fn,self,args);
      assert.equal(text,String.fromCharCode(next),path);
      generated++;
      return text;
    });
    track(ctx,name,(fn,self,args)=>{
      assert.equal(generated,parsed+1,path);
      assert.equal(args.length,integer?2:1,path);
      if (integer) assert.equal(args[1],36,path);
      assert.equal(args[0],prefix+String.fromCharCode(next),path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,answer,path);
      parsed++;
      next++;
      return value;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.index,65536,path);
    assert.equal(ctx.count,probes,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.indexO,0,path);
    for (const k of ["indexP","hexO","hexP"]) {
      assert.equal(Object.hasOwn(ctx,k),true,path);
      assert.equal(ctx[k],undefined,path);
    }
    if (instrument) {
      assert.equal(generated,probes,path);
      assert.equal(parsed,probes,path);
      assert.equal(next,65536,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  const finish=capture(ctx,row.path,spec,false);
  return result=>{
    finish(result);
    gate.trace(row,mode,spec,source,other=>capture(other,row.path,spec,true));
  };
}

export const numericUnits=makeObserver(
  new Map([...cases].filter(([,spec])=>spec.profile==="numericUnits")),monitor);

export function validateNumericUnitsRadix(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,"numericUnitsRadix",row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],required.modes,[],[extra],[...helpers.keys()]],row.path);
}

export function observeNumericUnitsRadix({row,source,profile},harness) {
  validateNumericUnitsRadix(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const spec=cases.get(row.path);
  gate.requireSource(row,spec,source);
  for(const mode of row.modes) {
    gate.trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,false));
    gate.trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,true));
  }
  return row.modes.length;
}
