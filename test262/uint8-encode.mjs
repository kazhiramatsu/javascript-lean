import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/prototype/toBase64/alphabet.js",{"sha256":"4a7a0dd8e125255bbd62e63df15c50cdf710cb8082860852c4875217c1a45c45","kind":"alphabet","probes":4,"profile":"uint8Encode"}],
  ["test/built-ins/Uint8Array/prototype/toBase64/omit-padding.js",{"sha256":"33da97186c01c7c0685d1eda045f3bd548d2e7c951b42dc3422be01bd736d992","kind":"omit-padding","probes":10,"profile":"uint8Encode"}],
  ["test/built-ins/Uint8Array/prototype/toBase64/option-coercion.js",{"sha256":"255a68d7da17c963cefcfbd7c823885b7e751416a1a9e425b2871eeb24b10740","kind":"option-coercion","probes":7,"profile":"uint8Encode"}],
  ["test/built-ins/Uint8Array/prototype/toBase64/results.js",{"sha256":"3d59d592823b74971cc54fc549ba7f317898d71c74e0bf7d24776e72213cb756","kind":"results","probes":7,"profile":"uint8Encode"}],
]);

const profile = "uint8Encode";
const gate = pinned(cases,new Map([[profile,{modes:["sloppy","strict"],flags:[]}]]));
export const { verifyEval, permitsEval } = gate;

// Each call records the pre-accessor bytes, own option values or trap identity,
// a string result or TypeError, and the post-accessor bytes when changed.
const two = [199,239], three = [...two,242], hi = [255];
const defaults = {alphabet:"base64"}, url = {alphabet:"base64url"};
const plans = {
  alphabet:[
    [three,undefined,"x+/y"],[three,defaults,"x+/y"],
    [three,url,"x-_y"],[three,{alphabet:"other"},null]
  ],
  "omit-padding":[
    [two,undefined,"x+8="],[two,{omitPadding:false},"x+8="],
    [two,{omitPadding:true},"x+8"],[hi,{omitPadding:true},"/w"],
    [two,url,"x-8="],[two,{...url,omitPadding:false},"x-8="],
    [two,{...url,omitPadding:true},"x-8"],[hi,{...url,omitPadding:true},"_w"],
    [hi,{omitPadding:0},"/w=="],[hi,{omitPadding:1},"/w"]
  ],
  results:["","Zg==","Zm8=","Zm9v","Zm9vYg==","Zm9vYmE=","Zm9vYmFy"]
    .map((s,i)=>[[102,111,111,98,97,114].slice(0,i),undefined,s]),
  "option-coercion":[
    [[0,0],"box",null],[[0,0],"poison",null],
    [three,"base64UrlOptions","x-_y"],[[0],"receiverMutatingOptions","/w==",[255]]
  ]
};

function capture(ctx,path,spec,auxiliary) {
  const calls = plans[spec.kind], hooks = spec.kind==="option-coercion";
  const observed = hooks ? [null,null,0,"x-_y",1,"/w==",255] : calls.map(row=>row[2]);
  const point = hooks ? [0,1,3,5] : calls.map((_,i)=>i);
  const views = new Set(), getters = new Map();
  const valueOf=ctx.String.prototype.valueOf;
  let probes=0,used=0,thrown=0,active=false,raised;
  function watch(obj,key,apply) {
    const descriptor=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  }
  function requireTypeError(err) {
    assert.equal(err.constructor,ctx.TypeError,path);
    assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
  }
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args.length,2,path);
    const value=observed[probes++];
    assert.notEqual(value,undefined,path);
    assert.notEqual(value,null,path);
    assert.deepEqual([...args],[value,value],path);
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(observed[probes],null,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    let rejected=0;
    args[1]=new Proxy(args[1],{apply(inner,receiver,params) {
      assert.equal(active,false,path);
      active=true;
      raised=undefined;
      try { return Reflect.apply(inner,receiver,params); }
      catch(e) {
        requireTypeError(e);
        if(auxiliary) assert.equal(e,raised,path);
        ++rejected;
        throw e;
      } finally { active=false; }
    }});
    const result=Reflect.apply(fn,self,args);
    assert.equal(rejected,1,path);
    ++probes;
    return result;
  });
  if (auxiliary) {
    if(hooks) watch(ctx.Object,"defineProperty",(fn,self,args)=>{
      const slot=getters.size===0 ? "base64UrlOptions" : "receiverMutatingOptions";
      assert.equal(args[0],ctx[slot],path);
      assert.equal(args[1],"alphabet",path);
      assert.ok(!getters.has(slot),path);
      getters.set(slot,0);
      args[2].get=new Proxy(args[2].get,{apply(getter,receiver,actual) {
        assert.equal(receiver,ctx[slot],path);
        assert.equal(actual.length,0,path);
        getters.set(slot,getters.get(slot)+1);
        const mutates=slot==="receiverMutatingOptions";
        assert.equal(used,mutates ? 4 : 3,path);
        if (mutates) assert.deepEqual([...ctx.array],[0],path);
        const answer=Reflect.apply(getter,receiver,actual);
        assert.equal(answer,mutates ? "base64" : "base64url",path);
        if (mutates) assert.deepEqual([...ctx.array],[255],path);
        return answer;
      }});
      return Reflect.apply(fn,self,args);
    });
    watch(ctx.Uint8Array.prototype,"toBase64",(native,receiver,args)=>{
      assert.equal(probes,point[used],path);
      const [before,opt,expected,after=before]=calls[used++];
      assert.equal(active,expected===null,path);
      assert.ok(!views.has(receiver),path);
      views.add(receiver);
      assert.equal(Object.getPrototypeOf(receiver),ctx.Uint8Array.prototype,path);
      assert.deepEqual([...receiver],before,path);
      assert.equal(args.length,opt===undefined ? 0 : 1,path);
      if (typeof opt==="object") assert.deepEqual({...args[0]},opt,path);
      if (opt==="box") {
        assert.equal(Object.getPrototypeOf(args[0].alphabet),ctx.String.prototype,path);
        assert.equal(Reflect.apply(valueOf,args[0].alphabet,[]),"base64",path);
      }
      if (opt==="poison") assert.equal(args[0].alphabet,ctx.throwyToString,path);
      if (opt==="base64UrlOptions" || opt==="receiverMutatingOptions") {
        assert.equal(args[0],ctx[opt],path);
        if (opt==="receiverMutatingOptions") assert.equal(receiver,ctx.array,path);
      }
      try {
        const value=Reflect.apply(native,receiver,args);
        assert.equal(value,expected,path);
        return value;
      } catch(e) {
        if(expected!==null) throw e;
        requireTypeError(e);
        thrown++;
        raised=e;
        throw e;
      } finally { assert.deepEqual([...receiver],after,path); }
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(probes,spec.probes,path);
    assert.equal(probes,observed.length,path);
    if (hooks) {
      assert.equal(ctx.toStringCalls,0,path);
      assert.equal(ctx.alphabetAccesses,1,path);
      assert.equal(ctx.result,"/w==",path);
      assert.deepEqual([...ctx.array],[255],path);
    }
    if (auxiliary) {
      assert.equal(used,calls.length,path);
      assert.equal(thrown,observed.filter(x=>x===null).length,path);
      assert.deepEqual([...getters.values()],hooks ? [1,1] : [],path);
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
export const uint8Encode = makeObserver(cases,monitor);
