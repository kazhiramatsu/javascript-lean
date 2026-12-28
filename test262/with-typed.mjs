import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/with/set-mutable-binding-binding-deleted-with-typed-array-in-proto-chain-strict-mode.js",{"sha256":"9d130255780c1b557606655d834e33acd1e8b39f2a67f27665f172f6ba75dd4d","kind":"captured","probes":2}],
  ["test/language/statements/with/set-mutable-binding-binding-deleted-with-typed-array-in-proto-chain.js",{"sha256":"ee45a6317ace1932a3a0d965c6831f517b4d4b1960a449481a90e3a60a892d27","kind":"direct","probes":1}],
]);


export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const { path } = row;
  assert.equal(mode,"sloppy",path);
  const strictCall = spec.kind === "captured";
  const error = ctx.ReferenceError;
  const proto = error.prototype;
  const arrayProto = ctx.Int32Array.prototype;
  const typedProto = Object.getPrototypeOf(arrayProto);
  const getter = key => Object.getOwnPropertyDescriptor(typedProto,key).get;
  const length = getter("length"), byteLength = getter("byteLength");
  const offset = getter("byteOffset"), buffer = getter("buffer");
  const arrayBufferProto = ctx.ArrayBuffer.prototype;
  const storageLength = Object.getOwnPropertyDescriptor(arrayBufferProto,"byteLength").get;
  const checkNoFailure = noFailure(ctx,path);
  const names = ["typedArray","env"];
  bindings(ctx,path,names,new Map());
  let asserted = 0, called = 0, caught = 0, compared = 0;
  let savedEnv, savedArray, savedBuffer;

  function snapshot(hasNaN) {
    const a = ctx.typedArray, env = ctx.env;
    const bytes = Reflect.apply(buffer,a,[]);
    if (savedEnv === undefined) {
      savedEnv = env;
      savedArray = a;
      savedBuffer = bytes;
    }
    assert.equal(env,savedEnv,path);
    assert.equal(a,savedArray,path);
    assert.equal(bytes,savedBuffer,path);
    assert.equal(Object.getPrototypeOf(env),a,path);
    assert.equal(Object.getPrototypeOf(a),arrayProto,path);
    assert.equal(Object.getPrototypeOf(bytes),arrayBufferProto,path);
    assert.equal(Reflect.apply(length,a,[]),10,path);
    assert.equal(Reflect.apply(byteLength,a,[]),40,path);
    assert.equal(Reflect.apply(storageLength,bytes,[]),40,path);
    assert.equal(Reflect.apply(offset,a,[]),0,path);
    for (let i=0;i<10;i++) assert.equal(a[i],0,path);
    assert.equal(Reflect.has(a,"NaN"),false,path);
    assert.equal(Reflect.ownKeys(env).length,hasNaN ? 1 : 0,path);
    const d = Object.getOwnPropertyDescriptor(env,"NaN");
    if (hasNaN) {
      assert.equal(d.value,100,path);
      assert.equal(d.writable,false,path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.configurable,true,path);
    } else {
      assert.equal(d,undefined,path);
    }
    const nan = Object.getOwnPropertyDescriptor(ctx,"NaN");
    assert.ok(Number.isNaN(nan.value),path);
    assert.equal(nan.writable || nan.enumerable || nan.configurable,false,path);
  }

  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.ok(strictCall,path);
      assert.equal(++asserted,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],error,path);
      snapshot(true);
      const cb = new Proxy(args[1],{
        apply(f,self,params) {
          assert.equal(++called,1,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(f,self,params);
          } catch (reason) {
            assert.equal(++caught,1,path);
            assert.equal(reason.constructor,error,path);
            assert.equal(Object.getPrototypeOf(reason),proto,path);
            snapshot(false);
            throw reason;
          }
        }
      });
      const out = Reflect.apply(fn,receiver,[error,cb]);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(++compared,1,path);
      assert.equal(caught,strictCall ? 1 : 0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      assert.equal(args[1],undefined,path);
      snapshot(false);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  return result => {
    checkNoFailure();
    assert.equal(result,undefined,path);
    assert.equal(asserted+compared,spec.probes,path);
    assert.equal(asserted,strictCall ? 1 : 0,path);
    assert.equal(called,asserted,path);
    assert.equal(caught,called,path);
    assert.equal(compared,1,path);
    snapshot(false);
    bindings(ctx,path,names,new Map([["env",savedEnv],["typedArray",savedArray]]));
  };
});
