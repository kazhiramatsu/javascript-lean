import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/fromBase64/option-coercion.js",{"sha256":"9ab0edd2f49fba7f2ae8e6b3e16d56184b89b1e8215fbe94f387c068fe906f50","kind":"fromBase64","probes":10,"profile":"uint8Options"}],
  ["test/built-ins/Uint8Array/prototype/setFromBase64/option-coercion.js",{"sha256":"689ab7c860d531d5dfec23b0273e61f44154dacf5ce23aa57351fcce7f536598","kind":"setFromBase64","probes":14,"profile":"uint8Options"}],
]);

const profile = "uint8Options";
const helpers = new Map(scripts);
helpers.set("compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
const gate = pinned(cases,new Map([[profile,{includes:["compareArray.js"],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,{kind,probes},instrument) {
  const store=kind==="setFromBase64", one=[102], three=[199,239,242];
  const url=store ? [...three,255] : three, std=store ? [...one,255,255,255] : one;
  const rejection=ctx.TypeError;
  const expected=[rejection,rejection,rejection,0,rejection,0,
    ...(store ? [4,3] : []),url,1,...(store ? [4,1] : []),std,1];
  let index=0, active=false, calls=0, thrown=0, nested;
  const effects=[], reported=new Set(), buffers=new Set();
  const valueOf=ctx.String.prototype.valueOf;
  function watch(obj,k,apply) {
    const desc=Object.getOwnPropertyDescriptor(obj,k);
    Object.defineProperty(obj,k,{...desc,value:new Proxy(desc.value,{apply})});
  }
  function bytes(x,values) {
    assert.equal(Object.getPrototypeOf(x),ctx.Uint8Array.prototype,path);
    assert.equal(x.byteOffset,0,path);
    assert.equal(x.buffer.byteLength,values.length,path);
    assert.equal(x.buffer.detached,false,path);
    assert.deepEqual([...x],values,path);
  }
  for(const k of ["throws","sameValue","compareArray"]) watch(ctx.assert,k,(fn,self,args)=>{
    const wanted=expected[index++];
    assert.equal(args.length,2,path);
    if (wanted===rejection) {
      assert.equal(k,"throws",path);
      assert.equal(args[0],rejection,path);
      let rejected=0;
      args[1]=new Proxy(args[1],{apply(body,that,params) {
        assert.equal(active,false,path);
        active=true;
        nested=undefined;
        try { return Reflect.apply(body,that,params); }
        catch(e) {
          assert.equal(Object.getPrototypeOf(e),rejection.prototype,path);
          if(instrument) assert.equal(e,nested,path);
          ++rejected;
          throw e;
        } finally { active=false; }
      }});
      const output=Reflect.apply(fn,self,args);
      assert.equal(rejected,1,path);
      return output;
    }
    if (Array.isArray(wanted)) {
      assert.equal(k,"compareArray",path);
      bytes(args[0],wanted);
      assert.deepEqual([...args[1]],wanted,path);
    } else {
      assert.equal(k,"sameValue",path);
      assert.equal(typeof wanted,"number",path);
      assert.deepEqual([...args],[wanted,wanted],path);
    }
    return Reflect.apply(fn,self,args);
  });
  if(instrument) {
    watch(ctx.Object,"defineProperty",(fn,self,args)=>{
      const alpha=args[1]==="alphabet";
      assert.equal(args[0],alpha ? ctx.base64UrlOptions : ctx.strictOptions,path);
      assert.equal(args[1],alpha ? "alphabet" : "lastChunkHandling",path);
      args[2].get=new Proxy(args[2].get,{apply(body,receiver,params) {
        assert.equal(calls,alpha ? 5 : 6,path);
        assert.equal(receiver,args[0],path);
        assert.equal(params.length,0,path);
        const value=Reflect.apply(body,receiver,params);
        assert.equal(value,alpha ? "base64url" : "strict",path);
        effects.push(args[1]);
        return value;
      }});
      return Reflect.apply(fn,self,args);
    });
    watch(store ? ctx.Uint8Array.prototype : ctx.Uint8Array,kind,(fn,self,args)=>{
      const pos=calls++, key=pos%2 ? "lastChunkHandling" : "alphabet";
      const ff=Array(pos<4 ? 3 : 4).fill(255);
      assert.equal(active,pos<4,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],pos===4 ? "x-_y" : "Zg==",path);
      assert.deepEqual(Reflect.ownKeys(args[1]),[key],path);
      if (pos<2) {
        const box=args[1][key];
        assert.equal(Object.getPrototypeOf(box),ctx.String.prototype,path);
        assert.equal(Reflect.apply(valueOf,box,[]),pos===0 ? "base64" : store ? "strict" : "loose",path);
      } else if(pos<4) assert.equal(args[1][key],ctx.throwyToString,path);
      else assert.equal(args[1],pos===4 ? ctx.base64UrlOptions : ctx.strictOptions,path);
      if (store) {
        bytes(self,ff);
        assert.ok(!buffers.has(self.buffer),path);
        buffers.add(self.buffer);
      } else assert.equal(self,ctx.Uint8Array,path);
      let result;
      try { result=Reflect.apply(fn,self,args); }
      catch(e) {
        if(pos>=4) throw e;
        assert.equal(e.constructor,rejection,path);
        if (store) bytes(self,ff);
        nested=e;
        ++thrown;
        throw e;
      }
      assert.ok(pos>=4 && pos<6,path);
      assert.ok(!reported.has(result),path);
      reported.add(result);
      const image=pos===4 ? url : std;
      if(store) {
        bytes(self,image);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(result),["read","written"],path);
        for(const [name,value] of [["read",4],["written",pos===4 ? 3 : 1]]) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(result,name),
            {value,enumerable:true,configurable:true,writable:true},path);
        }
      } else {
        bytes(result,image);
        assert.ok(!buffers.has(result.buffer),path);
        buffers.add(result.buffer);
      }
      return result;
    });
  }
  return finish=>{
    assert.equal(finish,undefined,path);
    assert.equal(index,probes,path);
    assert.equal(index,expected.length,path);
    assert.equal(ctx.toStringCalls,0,path);
    assert.equal(ctx.alphabetAccesses,1,path);
    assert.equal(ctx.lastChunkHandlingAccesses,1,path);
    if (instrument) {
      assert.equal(calls,6,path);
      assert.equal(thrown,4,path);
      assert.deepEqual(effects,["alphabet","lastChunkHandling"],path);
      assert.equal(buffers.size,store ? 6 : 2,path);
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

export const uint8Options = makeObserver(cases,monitor);
