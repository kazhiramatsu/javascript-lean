import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A2.3_T1.js",{"sha256":"be3a86ce1792248ae39eee0bf0dd566ff98b837445971e24f8e523d552ba1699","kind":"two","probes":1920,"profile":"uriOctets","name":"decodeURI","width":2,"helpers":1950}],
  ["test/built-ins/decodeURI/S15.1.3.1_A2.4_T1.js",{"sha256":"ba3cc547d25d05fc74c2ae19de7c9a36bdf507264600126fcfa0c04c00337d53","kind":"three","probes":61440,"profile":"uriOctets","name":"decodeURI","width":3,"helpers":62416}],
  ["test/built-ins/decodeURI/S15.1.3.1_A2.5_T1.js",{"sha256":"73144c6e18e008264415ebc7224cfe8a00ac36550efff62f1f3407a6be6f4cd7","kind":"four","probes":983040,"profile":"uriOctets","name":"decodeURI","width":4,"helpers":998645}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A2.3_T1.js",{"sha256":"8de0b76c0d59bf624b679ace773e350a5f0d1542677de8ade4edaa40a6582f80","kind":"two","probes":1920,"profile":"uriOctets","name":"decodeURIComponent","width":2,"helpers":1950}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A2.4_T1.js",{"sha256":"1a4e796e0c51cf0dca42ebbb3acb5cc7f5aef2975ba514dd424c175d7f5c8bbf","kind":"three","probes":61440,"profile":"uriOctets","name":"decodeURIComponent","width":3,"helpers":62416}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A2.5_T1.js",{"sha256":"9f6346d52bffc388b5d8ddf5f9f6b13095e9062f5c871b38b29de9663d1b3e40","kind":"four","probes":983040,"profile":"uriOctets","name":"decodeURIComponent","width":4,"helpers":998645}],
]);

const profile = "uriOctets";
const extra = "decimalToHexString.js";
const helpers = new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const gate = pinned(cases,new Map([[profile,{scriptTimeoutMs:5000,includes:[extra],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;
function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


const percent = Array.from({length:256},(_,n)=>"%"+n.toString(16).toUpperCase().padStart(2,"0"));
const codePoint = String.fromCodePoint;
const apply = Reflect.apply;

// The host computes the byte windows from the expected Unicode scalar.
// No call to either of the URI intrinsics supplies the expected answer.
function capture(ctx,path,{name,width,helpers:expectedHelpers,probes},instrument) {
  const first = width===2 ? 128 : width===3 ? 2048 : 131072;
  const end = width===2 ? 2048 : width===3 ? 65536 : 1114112;
  const mark = width===2 ? 192 : width===3 ? 224 : 240;
  const byte = (cp,i) => i===1 ? mark+(cp>>((width-1)*6)) : 128+((cp>>((width-i)*6))&63);
  const fail = where => assert.fail(path+" at U+"+cp.toString(16)+" during "+where);
  let cp=first,position=1,helpers=0,calls=0,comparisons=0;
  let spelling="",expected="";
  if(instrument) {
    track(ctx,"decimalToHexString",()=>fail("unexpected diagnostic"));
    track(ctx,"decimalToPercentHexString",(fn,self,args)=>{
      if(cp>=end || position>width) fail("unexpected helper");
      const b=byte(cp,position);
      if(args.length!==1 || args[0]!==b) fail("helper argument");
      if(position===width && ctx.count!==calls+(width===4 ? 0 : 1)) fail("count before last helper");
      const value=apply(fn,self,args);
      if(value!==percent[b]) fail("helper result");
      // A trailing-byte increment reuses the unchanged leading escapes.
      spelling = spelling.slice(0,(position-1)*3)+value;
      helpers++; position++;
      return value;
    });
    track(ctx,name,(fn,self,args)=>{
      if(position!==width+1 || cp>=end || args.length!==1 || args[0]!==spelling) fail("decoder argument");
      if(ctx.index!==cp || ctx.count!==calls+1) fail("index or count");
      expected=codePoint(cp);
      const value=apply(fn,self,args);
      if(value!==expected) fail("decoder result");
      position++; calls++;
      return value;
    });
    track(ctx.String,"fromCharCode",(fn,self,args)=>{
      if(position!==width+2 || cp>=end) fail("argument order");
      if(width===4) {
        if(args.length!==2 || args[0]!==expected.charCodeAt(0) || args[1]!==expected.charCodeAt(1))
          fail("surrogate order");
      } else if(args.length!==1 || args[0]!==cp) fail("BMP unit");
      const value=apply(fn,self,args);
      if(value!==expected) fail("fromCharCode result");
      comparisons++;
      const prev=cp;
      cp++;
      if(cp===0xd800) cp=0xe000;
      if(cp<end) {
        position=width;
        while(position>1 && byte(cp,position-1)!==byte(prev,position-1)) position--;
      }
      return value;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.count,probes,path);
    assert.equal(ctx.index,end-1,path);
    assert.equal(ctx.indexO,0,path);
    assert.equal(ctx.indexP,undefined,path);
    assert.equal(ctx.hexO,undefined,path);
    assert.equal(ctx.hexP,undefined,path);
    let label="hexB1",tail="";
    for(let i=1;i<=width;i++) {
      assert.equal(ctx["indexB"+i],i===1 ? byte(end-1,1)+1 : 192,path);
      if(i!==1) label+="_B"+i;
      tail+=percent[byte(end-1,i)];
      assert.equal(ctx[label],tail,path);
    }
    if(width===4) {
      assert.equal(ctx.L,0xdfff,path);
      assert.equal(ctx.H,0xdbff,path);
    }
    if(instrument) {
      assert.equal(cp,end,path);
      assert.equal(position,width+2,path);
      assert.equal(helpers,expectedHelpers,path);
      assert.equal(calls,probes,path);
      assert.equal(comparisons,probes,path);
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

export const uriOctets = makeObserver(cases,monitor);
