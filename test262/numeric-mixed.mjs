import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseInt/S15.1.2.2_A7.2_T1.js",{"sha256":"a8a4234ec0b14605ee8cffeaba08e4c412aee1e0c911ce250ec791e0a5c6beaa","kind":"plain","probes":350,"profile":"numericMixed","message":"parseInt(\"str + R_digit2[k - 2], i) must return the value of num"}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.3_T1.js",{"sha256":"f8ee6f09c135bd03cd773f201cd3582eb9e4e311551391a283523ddbd0e4dc91","kind":"signed","probes":350,"profile":"numericMixed","message":"parseInt(\"str + R_digit2[k - 2], i) must return num * sign"}],
]);

const profiles=new Map([["numericMixed",{modes:["sloppy","strict"],flags:[],includes:[]}]]);
const helpers=new Map([...scripts,...[]]);
const {verifyEval,requireSource,trace}=pinned(cases,profiles,helpers);

export function validateNumericMixed(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...helpers.keys()]],row.path);
}

function capture(ctx,path,{kind,probes,message},instrument) {
  const withSign=kind==="signed";
  const upper=Array.from("123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ");
  const lower=Array.from("123456789abcdefghijklmnopqrstuvwxyz");
  const expected=[];
  for(let radix=2;radix<=36;radix++) {
    for(let j=0;j<10;j++) {
      const sign=withSign && (j&1)?-1:1;
      let s=withSign?(sign>0?"+":"-"):"";
      let total=0n;
      let power=1n;
      const start=Math.max(2,radix-j);
      for(let digit=start-1;digit<radix;digit++) {
        s+=(digit%2===1?upper:lower)[digit-1];
        total=total*BigInt(radix)+BigInt(digit);
        power*=BigInt(radix);
      }
      assert.ok(total<=9007199254740991n && power<=9007199254740991n,path);
      expected.push({radix,j,start,s,sign,n:Number(total),power:Number(power)});
    }
  }
  let maxCalls=0,calls=0,checks=0;
  function track(holder,key,apply) {
    const d=Object.getOwnPropertyDescriptor(holder,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
  }
  function state(e) {
    assert.equal(ctx.k0,e.start,path);
    assert.equal(ctx.k,e.radix+1,path);
    assert.equal(ctx.str,e.s,path);
    assert.equal(ctx.num,e.n,path);
    assert.equal(ctx.pow,e.power,path);
    if (withSign) assert.equal(ctx.sign,e.sign,path);
    else assert.equal(Object.hasOwn(ctx,"sign"),false,path);
  }
  assert.equal(expected.length,probes,path);
  if (instrument) {
    track(ctx.Math,"max",(fn,self,args)=>{
      assert.equal(self,ctx.Math,path);
      assert.equal(maxCalls,checks,path);
      assert.equal(calls,checks,path);
      const e=expected[maxCalls++];
      assert.equal(ctx.i,e.radix,path);
      assert.equal(ctx.j,e.j,path);
      assert.equal(ctx.str,withSign?e.s.slice(0,1):"",path);
      assert.equal(ctx.num,0,path);
      assert.equal(ctx.pow,1,path);
      assert.deepEqual([...args],[2,e.radix-e.j],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,e.start,path);
      return result;
    });
    track(ctx,"parseInt",(fn,self,args)=>{
      assert.equal(maxCalls,calls+1,path);
      assert.equal(calls,checks,path);
      const e=expected[calls++];
      state(e);
      assert.deepEqual([...args],[e.s,e.radix],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,e.n*e.sign,path);
      return result;
    });
  }
  track(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    if (instrument) assert.equal(calls,checks+1,path);
    const e=expected[checks++];
    assert.equal(ctx.i,e.radix,path);
    assert.equal(ctx.j,e.j,path);
    state(e);
    const x=e.n*e.sign;
    assert.deepEqual([...args],[x,x,message],path);
    const result=Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    return result;
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,probes,path);
    if (instrument) {
      assert.equal(calls,probes,path);
      assert.equal(maxCalls,probes,path);
    }
    assert.equal(ctx.i,37,path);
    assert.equal(ctx.j,10,path);
    assert.deepEqual([...ctx.R_digit1],upper,path);
    assert.deepEqual([...ctx.R_digit2],lower,path);
    state(expected.at(-1));
  };
}

export function observeNumericMixed({row,source,profile},harness) {
  validateNumericMixed(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const spec=cases.get(row.path);
  requireSource(row,spec,source);
  for(const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,false));
    trace(row,mode,spec,source,ctx=>capture(ctx,row.path,spec,true));
  }
  return row.modes.length;
}
