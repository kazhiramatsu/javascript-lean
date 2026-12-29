import assert from "node:assert/strict";
import { detachHost } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/fromBase64/nonconstructor.js",{"sha256":"c1fcba2f6ffad3847ac88f728a718d6db8aad371bf9f83478b99c7e1d1d8066a","kind":"fromBase64","probes":2,"profile":"uint8GuardConstructor","detach":0}],
  ["test/built-ins/Uint8Array/fromBase64/string-coercion.js",{"sha256":"8b4242565f983bc4f44be3d7e028ea4258fc78dff78255e2abac4af76f20272b","kind":"fromBase64","probes":5,"profile":"uint8Guard","detach":0}],
  ["test/built-ins/Uint8Array/fromHex/nonconstructor.js",{"sha256":"9c116c2f1e9a6268c0be890d968ef74bf10dd03e984eb828970c3e4ef437ffb2","kind":"fromHex","probes":2,"profile":"uint8GuardConstructor","detach":0}],
  ["test/built-ins/Uint8Array/fromHex/string-coercion.js",{"sha256":"43fc8b3721f4d172a1a8bb59a0c71bbb03767c5b314c3d652b3ac15bbf37c0a4","kind":"fromHex","probes":2,"profile":"uint8Guard","detach":0}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/detached-buffer.js",{"sha256":"e0103354baae001abb05d866eb166dfa2b50c071400ce6178168a1f07624ea70","kind":"setFromBase64","probes":3,"profile":"uint8GuardDetach","detach":2}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/nonconstructor.js",{"sha256":"35e6bea1c65111f473d7fb9c4f4fd14e3ab276edf89e6ef79ac49c7c0d36f8e5","kind":"setFromBase64","probes":2,"profile":"uint8GuardConstructor","detach":0}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/string-coercion.js",{"sha256":"17eb0829c8ee4510e149555b5281bb3778029fc82bc77fd1b97ab53f54a3eb8c","kind":"setFromBase64","probes":5,"profile":"uint8Guard","detach":0}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/detached-buffer.js",{"sha256":"0641e1fd634ba8dcb812e5bb3d7bb0afb7e7066fe407ea0328c07d3f217804ad","kind":"setFromHex","probes":1,"profile":"uint8GuardDetach","detach":1}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/nonconstructor.js",{"sha256":"d278fbc4dc95add78b24f1d8d64169666c2af5e840c4e441607fe03ad6e07530","kind":"setFromHex","probes":2,"profile":"uint8GuardConstructor","detach":0}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/string-coercion.js",{"sha256":"0783659fdd9b8a016680f8699bbb6b850dcb9fc24c3aa73faa078a4cb6d78785","kind":"setFromHex","probes":2,"profile":"uint8Guard","detach":0}],
  ["test/built-ins/Uint8Array/prototype/toBase64/detached-buffer.js",{"sha256":"1684d08454ac1122986633ff73a408d7ce157c3df9f999cf09e0a0f0e7ad4114","kind":"toBase64","probes":4,"profile":"uint8GuardDetach","detach":2}],
  ["test/built-ins/Uint8Array/prototype/toBase64/nonconstructor.js",{"sha256":"1e8e0d8d8072305be67c6afcb5b294bce25a17fb38a3a8f740680fcebc24bdae","kind":"toBase64","probes":2,"profile":"uint8GuardConstructor","detach":0}],
  ["test/built-ins/Uint8Array/prototype/toHex/detached-buffer.js",{"sha256":"fe2ffb86f94dcf01e1154beb7da4c251bd77382ec89ffecb2cf76a088c0ecc84","kind":"toHex","probes":1,"profile":"uint8GuardDetach","detach":1}],
  ["test/built-ins/Uint8Array/prototype/toHex/nonconstructor.js",{"sha256":"74cea0241379bccb6319ba7cf6dcbc7ad1267eda00465987bd38364e7a13446c","kind":"toHex","probes":2,"profile":"uint8GuardConstructor","detach":0}],
]);

const core = "uint8Guard", ctor = core+"Constructor", detach = core+"Detach";
const guards = new Map([core,ctor,detach].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === ctor) {
    includes.push("isConstructor.js");
    helpers.set("isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32");
  }
  if (profile === detach) {
    includes.push("detachArrayBuffer.js");
    helpers.set("detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

function traceFor({profile,kind}) {
  if (profile===ctor) return ["reflect","negated","throws","TypeError"];
  if (profile===core) {
    const first = ["throws","call","fault","TypeError",0];
    return kind.endsWith("64") ? [...first,...first,0] : first;
  }
  const direct = ["detach","throws","callDetached","fault","TypeError"];
  if (!kind.endsWith("64")) return direct;
  const during = ["throws","call","getter","detach","fault","TypeError",1];
  return kind==="setFromBase64" ? [...direct,...during] :
    [...during,"detach","throws","callDetached","getter","fault","TypeError",1];
}

function capture(ctx,path,spec,auxiliary) {
  const {kind,profile} = spec;
  const events = [];
  const factory = kind.startsWith("from");
  const encode = kind.startsWith("to");
  const owner = factory ? ctx.Uint8Array : ctx.Uint8Array.prototype;
  const fn = owner[kind];
  assert.equal(typeof fn,"function",path);
  const checkDetach = auxiliary && spec.detach ? detachHost(ctx) : undefined;
  const expected = traceFor(spec);
  let probes=0, entries=0, active=false, optionGets=0;
  const buffers = new Set();
  function watch(object,k,apply) {
    const old = Object.getOwnPropertyDescriptor(object,k);
    Object.defineProperty(object,k,{...old,value:new Proxy(old.value,{apply})});
  }
  const caught = err => {
    assert.equal(err.constructor,ctx.TypeError,path);
    assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
  };
  if (profile===ctor) {
    watch(ctx,"assert",(original,receiver,args)=>{
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      const base = kind==="setFromHex" ? "target" : factory ? "Uint8Array" : "Uint8Array.prototype";
      assert.equal(args[1],base+"."+kind+" is not a constructor",path);
      probes++;
      events.push("negated");
      return Reflect.apply(original,receiver,args);
    });
  }
  watch(ctx.assert,"throws",(original,receiver,args)=>{
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    probes++;
    events.push("throws");
    const inner = new Proxy(args[1],{apply(f,self,a) {
      assert.equal(active,false,path);
      active=true;
      try { return Reflect.apply(f,self,a); }
      catch (err) {
        caught(err);
        events.push("TypeError");
        throw err;
      } finally { active=false; }
    }});
    return Reflect.apply(original,receiver,[args[0],inner]);
  });
  watch(ctx.assert,"sameValue",(original,receiver,args)=>{
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    probes++;
    events.push(args[0]);
    return Reflect.apply(original,receiver,args);
  });

  if (auxiliary && profile===ctor) {
    watch(ctx.Reflect,"construct",(original,receiver,a)=>{
      assert.equal(a.length,3,path);
      assert.equal(typeof a[0],"function",path);
      assert.equal(a[1].length,0,path);
      assert.equal(a[2],fn,path);
      try { return Reflect.apply(original,receiver,a); }
      catch (err) {
        caught(err);
        events.push("reflect");
        throw err;
      }
    });
  }
  if (auxiliary && profile!==ctor) {
    if (profile===detach) {
      watch(ctx,"$DETACHBUFFER",(original,self,args)=>{
        const b = args[0];
        assert.equal(args.length,1,path);
        assert.equal(b.detached,false,path);
        assert.ok(!buffers.has(b),path);
        buffers.add(b);
        const expectedTarget = encode ? (active || entries===0 ? ctx.array : ctx.detached) : ctx.target;
        assert.equal(b,expectedTarget.buffer,path);
        assert.equal(b.byteLength,encode ? 2 : 3,path);
        events.push("detach");
        const result = Reflect.apply(original,self,args);
        assert.equal(b.detached,true,path);
        assert.equal(b.byteLength,0,path);
        return result;
      });
    }
    // Accessors are non-configurable. Install the observation before
    // defineProperty and preserve the original receiver and return value.
    watch(ctx.Object,"defineProperty",(original,self,args)=>{
      const [obj,key,d] = args;
      assert.ok(key==="alphabet" || key==="lastChunkHandling",path);
      watch(d,"get",(getter,thisArg,a)=>{
        assert.equal(thisArg,obj,path);
        assert.equal(a.length,0,path);
        assert.equal(active,true,path);
        assert.equal(key,"alphabet",path);
        optionGets++;
        events.push("getter");
        const answer = Reflect.apply(getter,thisArg,a);
        assert.equal(answer,"base64",path);
        return answer;
      });
      return Reflect.apply(original,self,args);
    });
    watch(owner,kind,(original,self,args)=>{
      assert.equal(active,true,path);
      entries++;
      if (factory) assert.equal(self,owner,path);
      else assert.equal(Object.getPrototypeOf(self),ctx.Uint8Array.prototype,path);
      events.push(!factory && self.buffer.detached ? "callDetached" : "call");
      if (profile===core) {
        assert.equal(args.length,entries,path);
        assert.equal(args[0],ctx.throwyToString,path);
        if (!factory) assert.equal(self.length,10,path);
        if (entries===2) assert.equal(args[1],ctx.touchyOptions,path);
      } else if (encode) {
        assert.equal(args.length,kind==="toHex" ? 0 : 1,path);
        assert.equal(self,entries===1 ? ctx.array : ctx.detached,path);
        if (kind==="toBase64")
          assert.equal(args[0],entries===1 ? ctx.receiverDetachingOptions : ctx.sideEffectingOptions,path);
      } else {
        assert.equal(args.length,entries,path);
        assert.equal(self,ctx.target,path);
        assert.equal(args[0],kind==="setFromBase64" ? "Zg==" : "aa",path);
        if (entries===2) assert.equal(args[1],ctx.targetDetachingOptions,path);
      }
      try { return Reflect.apply(original,self,args); }
      catch (err) {
        caught(err);
        events.push("fault");
        if (profile===detach) assert.ok(self.buffer.detached,path);
        throw err;
      }
    });
  }

  return result => {
    assert.equal(result,undefined,path);
    assert.equal(probes,spec.probes,path);
    assert.deepEqual(events,auxiliary ? expected :
      expected.filter(x=>typeof x==="number" || ["negated","throws","TypeError"].includes(x)),path);
    if (profile===core) {
      assert.equal(ctx.toStringCalls,0,path);
      if (kind.endsWith("64")) assert.equal(ctx.optionAccesses,0,path);
    }
    if (profile===ctor && encode) assert.equal(ctx.uint8Array.length,8,path);
    if (auxiliary) {
      checkDetach?.(spec.detach);
      assert.equal(buffers.size,spec.detach,path);
      assert.equal(optionGets,profile===detach ?
        (kind==="toBase64"?2:kind==="setFromBase64"?1:0) : 0,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uint8Guard = makeObserver(select(cases,core),monitor);
export const uint8GuardDetach = makeObserver(select(cases,detach),monitor);
export const uint8GuardConstructor = makeObserver(select(cases,ctor),monitor);
