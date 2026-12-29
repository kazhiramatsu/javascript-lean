import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/encodeURI/S15.1.3.3_A1.1_T1.js",{"sha256":"eecb6562da7855d7613e2eff10ac1c0c3c1b76f937c9156bd1174d0fbfd4a6d0","kind":"unit","probes":1024,"profile":"uriSurrogates","name":"encodeURI","lo":56320,"hi":57343,"chars":[]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A1.1_T2.js",{"sha256":"aea6423be8057cf115e9e2d2f0d40fff9ac62c3b5f83d951b1d38b8e777750a0","kind":"suffix","probes":1024,"profile":"uriSurrogates","name":"encodeURI","lo":56320,"hi":57343,"chars":[]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A1.2_T1.js",{"sha256":"4cdb8e6cb4a90a1b536a6cc5680d26510a5d3bcb0c9b7d851cad1192c83dab9c","kind":"unit","probes":1024,"profile":"uriSurrogates","name":"encodeURI","lo":55296,"hi":56319,"chars":[]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A1.2_T2.js",{"sha256":"8393d06463ffe471db4362a72f9e50c8642e41eaec9524b2ab51c9ed3de2cd5e","kind":"prefix","probes":1024,"profile":"uriSurrogates","name":"encodeURI","lo":55296,"hi":56319,"chars":[]}],
  ["test/built-ins/encodeURI/S15.1.3.3_A1.3_T1.js",{"sha256":"f5a6665f4364e3c0e5b9a462465591290ebf1f2834489dd64129eb3261db1102","kind":"table","probes":7168,"profile":"uriSurrogates","name":"encodeURI","lo":55296,"hi":56319,"chars":[0,55295,55296,56318,56319,57344,65535]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A1.1_T1.js",{"sha256":"41149d929246eeaf26c543759b39a1d6e3b2ae98cb77bc81ba3504dffe5463fd","kind":"unit","probes":1024,"profile":"uriSurrogates","name":"encodeURIComponent","lo":56320,"hi":57343,"chars":[]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A1.1_T2.js",{"sha256":"6f1dfc13c845bce81842da5b21be568fd9ef6ae5d5d8c311638dfbf19a11d01c","kind":"suffix","probes":1024,"profile":"uriSurrogates","name":"encodeURIComponent","lo":56320,"hi":57343,"chars":[]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A1.2_T1.js",{"sha256":"7b0b7c3d7f4af2b52bb16630c9820018924842f7d7e1868a46c7cbe7e3696840","kind":"unit","probes":1024,"profile":"uriSurrogates","name":"encodeURIComponent","lo":55296,"hi":56319,"chars":[]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A1.2_T2.js",{"sha256":"4e639835d205ccf19a2d3e043bf221ea84660bb4b4a5ee74fb1ce969ece97186","kind":"prefix","probes":1024,"profile":"uriSurrogates","name":"encodeURIComponent","lo":55296,"hi":56319,"chars":[]}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A1.3_T1.js",{"sha256":"7bcb678221d97aa337ed24ddbcb33f494f333ade4b3894588be51a2880128d44","kind":"table","probes":7168,"profile":"uriSurrogates","name":"encodeURIComponent","lo":55296,"hi":56319,"chars":[0,55295,55296,56318,56319,57344,65535]}],
]);

const profile = "uriSurrogates";
const extra = "decimalToHexString.js";
const helpers = new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const gate = pinned(cases,new Map([[profile,{scriptTimeoutMs:5000,includes:[extra],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

function errors(ctx,path,fn,self,args,seen) {
  try {
    Reflect.apply(fn,self,args);
  } catch(e) {
    assert.equal(Object.getPrototypeOf(e),ctx.URIError.prototype,path);
    assert.ok(e instanceof ctx.URIError,path);
    assert.ok(!seen.has(e),path);
    seen.add(e);
    throw e;
  }
  assert.fail(path+": expected an abrupt URIError completion");
}

function capture(ctx,path,{name,kind,lo,hi,chars,probes},instrument) {
  const width=chars.length || 1;
  const seen=new WeakSet();
  const native=ctx.URIError;
  let next=0,caught=0,expected;
  const position=()=>{
    const row=lo+Math.floor(next/width), col=next%width;
    assert.ok(row<=hi,path);
    assert.equal(ctx.index,row,path);
    assert.equal(ctx.count,row-lo+1,path);
    if(chars.length) {
      assert.equal(ctx.indexC,col,path);
      assert.equal(ctx.res,true,path);
      return [row,chars[col]];
    }
    if(kind==="suffix") return [row,65];
    if(kind==="prefix") return [65,row];
    return [row];
  };
  if(instrument) {
    track(ctx,"decimalToHexString",()=>assert.fail(path+": diagnostic branch"));
    track(ctx.String,"fromCharCode",(fn,self,args)=>{
      assert.equal(expected,undefined,path);
      assert.equal(next,caught,path);
      const codes=position();
      assert.deepEqual([...args],codes,path);
      expected=Reflect.apply(fn,self,args);
      assert.equal(expected.length,codes.length,path);
      for(let j=0;j<codes.length;j++) assert.equal(expected.charCodeAt(j),codes[j],path);
      return expected;
    });
    track(ctx,name,(fn,self,args)=>{
      assert.equal(args.length,1,path);
      assert.equal(typeof expected,"string",path);
      assert.equal(args[0],expected,path);
      assert.equal(next,caught,path);
      expected=undefined;
      next++;
      return errors({URIError:native},path,fn,self,args,seen);
    });
    ctx.URIError=new Proxy(native,{get(fn,k,r) {
      const original=Reflect.get(fn,k,r);
      if(k!==ctx.Symbol.hasInstance) return original;
      return function(e) {
        assert.equal(caught+1,next,path);
        assert.equal(seen.has(e),true,path);
        const result=Reflect.apply(original,fn,[e]);
        assert.equal(result,true,path);
        caught++;
        return result;
      };
    }});
  }
  return value=>{
    assert.equal(value,undefined,path);
    assert.equal(ctx.index,hi+1,path);
    assert.equal(ctx.count,hi-lo+1,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.indexP,undefined,path);
    assert.equal(ctx.indexO,0,path);
    assert.equal(ctx.hexP,undefined,path);
    assert.equal(ctx.hexO,undefined,path);
    if(chars.length) {
      assert.deepEqual([...ctx.chars],chars,path);
      assert.equal(ctx.indexC,width,path);
      assert.equal(ctx.res,true,path);
    }
    if(instrument) {
      assert.equal(expected,undefined,path);
      assert.equal(next,probes,path);
      assert.equal(caught,probes,path);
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

export const uriSurrogates = makeObserver(cases,monitor);
