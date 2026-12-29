import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T1.js",{"sha256":"a799f55d4307aa538d63e70dccfd7ae6ab7b59553d3a16892d06ba5207152942","kind":"constant","probes":35,"profile":"numericRadix","upper":false,"labels":["parseInt(\"10$1\", i) must return the value of i"]}],
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T2.js",{"sha256":"ac965f90d8c20ed76f24df3446e777798e45f02685ff6fb899e932b35794827c","kind":"suffix","probes":35,"profile":"numericRadix","upper":true,"labels":["parseInt(R_digit[i - 2] + \"$\", 2) must return i - 1"]}],
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T3.js",{"sha256":"b557018c92bc9b763eb297753d87c359c53aca4daada92f931dac8f7b9c8f83a","kind":"suffix","probes":35,"profile":"numericRadix","upper":false,"labels":["parseInt(R_digit[i - 2] + \"$\", i) must return i - 1"]}],
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T4.js",{"sha256":"0c209da631bb9163ed3c68a2fe836f2ff6d6c2d0bebc62789f8597a43d2e06df","kind":"neighbor","probes":34,"profile":"numericRadix","upper":true,"labels":["parseInt(R_digit[i - 2] + R_digit[i - 1], i) must return i - 1"]}],
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T5.js",{"sha256":"65e6fe289138ce48fb9c481267743190952c507caa593817f31b7db4dfdc7972","kind":"neighbor","probes":34,"profile":"numericRadix","upper":false,"labels":["parseInt(R_digit[i - 2] + R_digit[i - 1], i) must return i - 1"]}],
  ["test/built-ins/parseInt/S15.1.2.2_A6.1_T6.js",{"sha256":"0d7313e7821de25edf5ec4d6b24f20c138cdb818e12f7c3a2a8ab8327e63a51a","kind":"statements","probes":9,"profile":"numericRadix","upper":false,"labels":["parseInt(\"0123456789\", 2) must return 1","parseInt(\"01234567890\", 3) must return 5","parseInt(\"01234567890\", 4) must return 27","parseInt(\"01234567890\", 5) must return 194","parseInt(\"01234567890\", 6) must return 1865","parseInt(\"01234567890\", 7) must return 22875","parseInt(\"01234567890\", 8) must return 342391","parseInt(\"01234567890\", 9) must return 6053444","parseInt(\"01234567890\", 10) must return the same value returned by Number(1234567890)"]}],
]);

const profiles=new Map([["numericRadix",{modes:["sloppy","strict"],flags:[],includes:[]}]]);
const helpers=new Map([...scripts,...[]]);
const {verifyEval,requireSource,trace}=pinned(cases,profiles,helpers);

export function validateNumericRadix(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...helpers.keys()]],row.path);
}

function watch(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function capture(ctx,path,{kind,probes,upper,labels},instrument) {
  const explicit=kind==="statements";
  const table=Array.from(upper?"123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ":"123456789abcdefghijklmnopqrstuvwxyz");
  const inputs=[];
  for (let r=2;r<probes+2;r++) {
    if (kind==="constant") inputs.push(["10$1",r,r]);
    else if (kind==="suffix") inputs.push([table[r-2]+"$",r,r-1]);
    else if (kind==="neighbor") inputs.push([table[r-2]+table[r-1],r,r-1]);
    else {
      const s=r===2?"0123456789":"01234567890";
      let n=0;
      for(const c of s) {
        const d=c.charCodeAt(0)-48;
        if (d>=r) break;
        n=n*r+d;
      }
      inputs.push([s,r,n]);
    }
  }
  let calls=0,checks=0,numbers=0;
  if (instrument) {
    watch(ctx,"parseInt",(fn,self,args)=>{
      assert.equal(calls,checks,path);
      assert.ok(calls<probes,path);
      const [s,r,n]=inputs[calls++];
      if (!explicit) assert.equal(ctx.i,r,path);
      assert.deepEqual([...args],[s,r],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,n,path);
      return value;
    });
    if (explicit) watch(ctx,"Number",(fn,self,args)=>{
      assert.equal(checks,8,path);
      assert.equal(calls,9,path);
      assert.equal(numbers++,0,path);
      assert.deepEqual([...args],[1234567890],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,1234567890,path);
      return out;
    });
  }
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.ok(checks<probes,path);
    const [,r,n]=inputs[checks];
    if(!explicit) assert.equal(ctx.i,r,path);
    if(instrument) {
      assert.equal(calls,checks+1,path);
      assert.equal(numbers,Number(explicit && checks===8),path);
    }
    assert.deepEqual([...args],[n,n,labels[explicit?checks:0]],path);
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    checks++;
    return out;
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,probes,path);
    if(instrument) {
      assert.equal(calls,probes,path);
      assert.equal(numbers,Number(explicit),path);
    }
    if(!explicit) assert.equal(ctx.i,probes+2,path);
    else assert.equal(Object.hasOwn(ctx,"i"),false,path);
    if(kind==="suffix" || kind==="neighbor") assert.deepEqual([...ctx.R_digit],table,path);
  };
}

export function observeNumericRadix({row,source,profile},harness) {
  validateNumericRadix(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const spec=cases.get(row.path);
  requireSource(row,spec,source);
  for(const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,false));
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,true));
  }
  return row.modes.length;
}
