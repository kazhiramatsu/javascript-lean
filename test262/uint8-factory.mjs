import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/fromBase64/ignores-receiver.js",{"sha256":"fc1c1b572b016d22d216931be2117c0583775a81903fa7e5737ac7946abbf49c","kind":"fromBase64","probes":2,"profile":"uint8Factory"}],
  ["test/built-ins/Uint8Array/fromHex/ignores-receiver.js",{"sha256":"45fc3fb55141f93d4afdc82431a2c31bfa958f9fdd78067a3a3187f172b33b3e","kind":"fromHex","probes":2,"profile":"uint8Factory"}],
]);

const profile = "uint8Factory";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,{kind,probes},instrument) {
  const ctor=ctx.Uint8Array, proto=ctor.prototype;
  const expected=kind==="fromBase64" ? ["Zg==",102] : ["aa",170];
  const views=[];
  let seen=0, derived;
  const check=x=>{
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.equal(x.length,1,path);
    assert.equal(x[0],expected[1],path);
    assert.equal(x.byteOffset,0,path);
    assert.equal(x.buffer.byteLength,1,path);
    assert.equal(Object.getPrototypeOf(x.buffer),ctx.ArrayBuffer.prototype,path);
  };
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],proto,path);
      assert.equal(args[1],proto,path);
      const x=seen++===0 ? ctx.noReceiver : ctx.fromSubclass;
      check(x);
      if (instrument) {
        assert.equal(views.length,seen,path);
        assert.equal(views.at(-1),x,path);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  if (instrument) {
    const desc=Object.getOwnPropertyDescriptor(ctor,kind);
    Object.defineProperty(ctor,kind,{...desc,value:new Proxy(desc.value,{
      apply(fn,self,args) {
        assert.equal(views.length,seen,path);
        assert.deepEqual([...args],[expected[0]],path);
        if (seen===0) assert.equal(self,undefined,path);
        else {
          assert.equal(seen,1,path);
          assert.equal(typeof self,"function",path);
          assert.equal(self.name,"Subclass",path);
          assert.equal(Object.getPrototypeOf(self),ctor,path);
          assert.equal(Object.hasOwn(self,kind),false,path);
          assert.equal(self[kind],ctx[kind],path);
          derived=self.prototype;
          assert.notEqual(derived,proto,path);
          assert.equal(Object.getPrototypeOf(derived),proto,path);
          assert.equal(derived.constructor,self,path);
        }
        const x=Reflect.apply(fn,self,args);
        check(x);
        views.push(x);
        return x;
      }
    })});
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    assert.equal(ctx[kind],ctor[kind],path);
    assert.notEqual(ctx.noReceiver,ctx.fromSubclass,path);
    assert.notEqual(ctx.noReceiver.buffer,ctx.fromSubclass.buffer,path);
    check(ctx.noReceiver);
    check(ctx.fromSubclass);
    if (instrument) {
      assert.equal(views.length,2,path);
      assert.notEqual(Object.getPrototypeOf(views[1]),derived,path);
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

export const uint8Factory = makeObserver(cases,monitor);
