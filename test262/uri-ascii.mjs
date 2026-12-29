import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A2.2_T1.js",{"sha256":"732ed88997debacd653e9148651f8d4b8c68b96b03a527157314bbef4dc904d6","kind":"decode","probes":117,"profile":"uriAscii","name":"decodeURI","component":false}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A2.2_T1.js",{"sha256":"19b094d25026d5518f27e99d9208ebf2cb3259e5bac0a4f7e2214b612ed3b571","kind":"decode","probes":128,"profile":"uriAscii","name":"decodeURIComponent","component":true}],
  ["test/built-ins/encodeURI/S15.1.3.3_A2.1_T1.js",{"sha256":"8f44b3cf79b011e54536c9774c903708a81598c4275bbb26d04db32708617613","kind":"encode","probes":46,"profile":"uriAscii","name":"encodeURI","component":false}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.1_T1.js",{"sha256":"14bd50220ac97bb5fcef1185f7bcdbdae20e63e03ff2c582cc3cf52508f0177e","kind":"encode","probes":57,"profile":"uriAscii","name":"encodeURIComponent","component":true}],
]);

const profile = "uriAscii";
const extra = "decimalToHexString.js";
const helpers = new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const gate = pinned(cases,new Map([[profile,{includes:[extra],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

const reserved=";/?:@&=+$,";
const unescaped="-_.!~*'()ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
const pct=u=>"%"+u.toString(16).padStart(2,"0").toUpperCase();
function plan(encoding,component) {
  const steps=[];
  function visited(name,s,u) {
    for(let j=0;j<s.length;j++) {
      steps.push([name,u,j]);
      if(s.charCodeAt(j)===u) return true;
    }
    return false;
  }
  for(let u=0;u<128;u++) {
    if(!encoding) steps.push(["format",u]);
    steps.push(["from",u]);
    if(!component && visited("uriReserved",reserved,u)) continue;
    if(encoding && visited("uriUnescaped",unescaped,u)) continue;
    if(!component && u===35) continue;
    steps.push(["convert",u]);
    if(encoding) steps.push(["upper",u],["format",u]);
  }
  return steps;
}

function capture(ctx,path,{name,kind,component,probes},instrument) {
  const encoding=kind==="encode";
  const steps=plan(encoding,component),undo=[];
  let cursor=0,calls=0,installed=false;
  const observe=(key,position)=>{
    const [tag,u,j]=steps[cursor++];
    assert.equal(tag,key,path);
    assert.equal(j,position,path);
    assert.equal(encoding?ctx.index:ctx.indexB1,u,path);
    assert.equal(ctx.count,u+1,path);
    if(position!==undefined) assert.equal(ctx.indexC,j,path);
    return u;
  };
  function watch(name,s) {
    const array=ctx[name];
    assert.deepEqual([...array],[...s],path);
    for(let j=0;j<s.length;j++) {
      const d=Object.getOwnPropertyDescriptor(array,j);
      Object.defineProperty(array,j,{enumerable:true,configurable:true,get(){
        assert.equal(this,array,path);
        observe(name,j);
        return d.value;
      }});
      undo.push(()=>Object.defineProperty(array,j,d));
    }
  }
  if(instrument) {
    track(ctx,"decimalToHexString",()=>assert.fail(path+": diagnostic reached"));
    track(ctx.String,"fromCharCode",(fn,self,args)=>{
      if(!installed) {
        if(!component) watch("uriReserved",reserved);
        if(encoding) watch("uriUnescaped",unescaped);
        installed=true;
      }
      const u=observe("from");
      assert.deepEqual([...args],[u],path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,String.fromCharCode(u),path);
      return got;
    });
    track(ctx,"decimalToPercentHexString",(fn,self,args)=>{
      const u=observe("format");
      assert.deepEqual([...args],[u],path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,pct(u),path);
      return got;
    });
    track(ctx,name,(fn,self,args)=>{
      const u=observe("convert");
      const raw=String.fromCharCode(u),encoded=pct(u);
      assert.deepEqual([...args],[encoding?raw:encoded],path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,encoding?encoded:raw,path);
      calls++;
      return got;
    });
    if(encoding) track(ctx.String.prototype,"toUpperCase",(fn,self,args)=>{
      const u=observe("upper");
      assert.equal(self,pct(u),path);
      assert.equal(args.length,0,path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,self,path);
      return got;
    });
  }
  return result=>{
    for(const restore of undo.reverse()) restore();
    assert.equal(result,undefined,path);
    assert.equal(ctx.count,128,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.indexP,undefined,path);
    assert.equal(ctx.indexO,0,path);
    assert.equal(ctx.hexO,undefined,path);
    assert.equal(ctx.hexP,undefined,path);
    assert.equal(ctx.index,encoding?128:127,path);
    if(!component) assert.deepEqual([...ctx.uriReserved],[...reserved],path);
    if(encoding) {
      assert.deepEqual([...ctx.uriUnescaped],[...unescaped],path);
      assert.equal(ctx.str,"\x7f",path);
      assert.equal(ctx.indexC,unescaped.length,path);
    } else {
      assert.equal(ctx.hex,"\x7f",path);
      assert.equal(ctx.hexB1,"%7F",path);
      assert.equal(ctx.indexB1,128,path);
      assert.equal(ctx.indexC,component?undefined:reserved.length,path);
    }
    if(instrument) {
      assert.equal(cursor,steps.length,path);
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

export const uriAscii = makeObserver(cases,monitor);
