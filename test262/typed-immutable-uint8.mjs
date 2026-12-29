import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/prototype/setFromBase64/throws-when-target-is-backed-by-immutable-arraybuffer.js",{"sha256":"fee923a3c18559334074de13d909df5121a3231fbc5590a73295679a21924b4c","kind":"setFromBase64","probes":6,"profile":"typedImmutableUint8","features":["TypedArray","uint8array-base64","immutable-arraybuffer"],"includes":["testTypedArray.js","compareArray.js"]}],
  ["test/built-ins/Uint8Array/prototype/setFromHex/throws-when-target-is-backed-by-immutable-arraybuffer.js",{"sha256":"073d49425690beff81d18ed6e2048453fe5242bd0eed3f76d8672a9fbec9d756","kind":"setFromHex","probes":4,"profile":"typedImmutableUint8","features":["TypedArray","uint8array-base64","immutable-arraybuffer"],"includes":["testTypedArray.js","compareArray.js"]}],
]);

function instrument(ctx,spec,path) {
  const base=spec.kind==="setFromBase64";
  const TA=ctx.Uint8Array, words=["1","2","3","4"], bytes=[1,2,3,4];
  const proto=ctx.ArrayBuffer.prototype;
  const seen=new Set(), thrown=new Set();
  let phase="helper", target, original, moved, options, getterCalls=0, checks=0, attempts=0;
  assert.equal(ctx.typedArrayCtorArgFactories.at(-1),ctx.makeImmutableArrayBuffer,path);
  assert.equal(typeof ctx.makeImmutableArrayBuffer,"function",path);

  function expect(step) { assert.equal(phase,step,path); }
  function watch(object,key,apply) {
    const d=Object.getOwnPropertyDescriptor(object,key);
    Object.defineProperty(object,key,{...d,value:new Proxy(d.value,{apply})});
  }
  function fresh(v) {
    assert.ok(!seen.has(v),path);
    seen.add(v);
  }
  function live(ab,locked) {
    assert.equal(Object.getPrototypeOf(ab),proto,path);
    assert.equal(ab.detached,false,path);
    assert.equal(ab.immutable,locked,path);
    assert.equal(ab.resizable,false,path);
    assert.equal(ab.byteLength,4,path);
    assert.deepEqual([...new TA(ab)],bytes,path);
  }
  function match(v,locked) {
    assert.equal(Object.getPrototypeOf(v),TA.prototype,path);
    assert.equal(v.length,4,path);
    assert.equal(v.byteOffset,0,path);
    assert.deepEqual([...v],bytes,path);
    live(v.buffer,locked);
    if(locked) {
      assert.equal(v,target,path);
      assert.equal(v.buffer,moved,path);
    }
  }

  watch(ctx,"testWithAllTypedArrayConstructors",(fn,self,args)=>{
    expect("helper");
    assert.equal(args.length,3,path);
    const [body,ctors,filters]=args;
    assert.deepEqual([...ctors],[TA],path);
    assert.deepEqual([...filters],["immutable"],path);
    phase="callback";
    const callback=new Proxy(body,{apply(cb,receiver,params) {
      expect("callback");
      assert.equal(params.length,2,path);
      const [ctor,factory]=params;
      assert.equal(ctor,TA,path);
      assert.equal(factory.name,"bound makeImmutableArrayBuffer",path);
      phase="factory";
      const observed=new Proxy(factory,{apply(f,that,inputs) {
        expect("factory");
        assert.equal(inputs.length,1,path);
        assert.deepEqual([...inputs[0]],words,path);
        phase="transfer";
        const out=Reflect.apply(f,that,inputs);
        expect("moved");
        assert.equal(out,moved,path);
        phase="throws";
        return out;
      }});
      const out=Reflect.apply(cb,receiver,[ctor,observed]);
      expect("end");
      assert.equal(out,undefined,path);
      phase="done";
      return out;
    }});
    const value=Reflect.apply(fn,self,[callback,ctors,filters]);
    expect("done");
    return value;
  });

  watch(proto,"transferToImmutable",(fn,self,args)=>{
    expect("transfer");
    assert.equal(args.length,0,path);
    original=self;
    fresh(original);
    live(original,false);
    moved=Reflect.apply(fn,self,args);
    fresh(moved);
    live(moved,true);
    assert.equal(original.detached,true,path);
    assert.equal(original.byteLength,0,path);
    phase="moved";
    return moved;
  });

  watch(TA.prototype,spec.kind,(fn,self,args)=>{
    expect("invoke");
    target??=self;
    match(self,true);
    assert.equal(args.length,base ? 2 : 1,path);
    assert.equal(args[0],attempts ? "" : base ? "Zm9v" : "666f6f",path);
    if (base) {
      const obj=args[1];
      assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(obj),["alphabet","lastChunkHandling"],path);
      if(attempts===0) {
        options=obj;
        for(const key of Reflect.ownKeys(obj)) {
          const d=Object.getOwnPropertyDescriptor(obj,key);
          assert.equal(d.set,undefined,path);
          assert.equal(typeof d.get,"function",path);
          Object.defineProperty(obj,key,{...d,get:new Proxy(d.get,{apply(g,receiver,a) {
            getterCalls++;
            return Reflect.apply(g,receiver,a);
          }})});
        }
      } else assert.equal(obj,options,path);
    }
    let caught;
    attempts++;
    try { Reflect.apply(fn,self,args); }
    catch(error) { caught=error; }
    assert.ok(caught instanceof ctx.TypeError,path);
    assert.equal(Object.getPrototypeOf(caught),ctx.TypeError.prototype,path);
    assert.equal(caught.constructor,ctx.TypeError,path);
    assert.ok(!thrown.has(caught),path);
    thrown.add(caught);
    assert.equal(getterCalls,0,path);
    match(self,true);
    phase="thrown";
    throw caught;
  });

  watch(ctx.assert,"throws",(fn,self,args)=>{
    expect("throws");
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],(attempts ? "empty " : "non-empty ")+(base ? "base64" : "hex"),path);
    phase="invoke";
    const answer=Reflect.apply(fn,self,args);
    expect("thrown");
    checks++;
    phase=base ? "log" : "compare";
    return answer;
  });

  watch(ctx.assert,"compareArray",(fn,self,args)=>{
    const log=phase==="log";
    assert.equal(args.length,3,path);
    const label=" ("+(attempts===1 ? "non-empty " : "empty ")+(base ? "base64" : "hex")+").";
    if(log) {
      assert.ok(base,path);
      for(const list of [args[0],args[1]]) {
        fresh(list);
        assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
        assert.equal(list.length,0,path);
      }
      assert.equal(args[2],"Must verify mutability before reading arguments"+label,path);
    } else {
      expect("compare");
      match(args[0],true);
      match(args[1],false);
      fresh(args[1].buffer);
      assert.equal(args[2],"Must not mutate contents"+label,path);
    }
    const answer=Reflect.apply(fn,self,args);
    checks++;
    phase=log ? "compare" : attempts===1 ? "throws" : "end";
    return answer;
  });
  return ()=>{
    expect("done");
    assert.equal(attempts,2,path);
    assert.equal(getterCalls,0,path);
    assert.equal(thrown.size,2,path);
    assert.equal(original.detached,true,path);
    match(target,true);
    assert.equal(checks,spec.probes,path);
    return checks;
  };
}

export const { identify:typedImmutableUint8Profile, metadata:typedImmutableUint8Metadata,
  observe:observeTypedImmutableUint8 } = immutableBufferVM(import.meta.url,cases,instrument);
