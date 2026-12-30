import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { requireDeepHelpers } from "./harness-deep.mjs";
import { scriptContext } from "./realm.mjs";

const path = "test/staging/sm/String/iterator_edge_cases.js";
const digest = "f38e43aa4386a453ac4858191895b0678dcb43b46973affccb3fd8528eb264bf";
const expression = '"x"[Symbol.iterator]()';
const iteratorProto = realm =>
  Object.getPrototypeOf(Reflect.apply(realm.String.prototype[Symbol.iterator],"",[]));

function record(value) {
  assert.deepEqual(Reflect.ownKeys(value),["value","done"],path);
  const keys = [];
  for (const key in value) keys.push(key);
  assert.deepEqual(keys,["value","done"],path);
  assert.equal(Symbol.toStringTag in value,false,path);
  assert.equal(Symbol.iterator in value,false,path);
  for (const [key,item] of [["value","x"],["done",false]])
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,key),
      {value:item,writable:true,enumerable:true,configurable:true},path);
}

// The home realm runs with string generation disabled. Only the pinned
// test can request this host. The guest always checks the input before
// applying its own intrinsic eval. No harness or host is installed there.
export function foreignStringHost(ctx,row,source,harness,trace=false) {
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.equal(sha256(source),digest,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.features,[],path);
  assert.deepEqual(row.flags,[],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.includes,["deepEqual.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","deepEqual.js"],path);
  requireDeepHelpers(harness);
  assert.ok(!("$262" in ctx),path);
  const home = iteratorProto(ctx);
  let phase = trace?"initial":"ready", guestIterator, result, localError;
  const step = (expected,next)=>{
    assert.equal(phase,expected,path);
    phase = next;
  };
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(args.length,0,path);
      step("ready","guest");
      const global = scriptContext({codeGeneration:{strings:true,wasm:false}});
      assert.ok(!("$262" in global) && !("assert" in global),path);
      assert.notEqual(global.eval,ctx.eval,path);
      assert.notEqual(global.TypeError,ctx.TypeError,path);
      const foreign = iteratorProto(global);
      assert.notEqual(home,foreign,path);
      global.eval = new Proxy(global.eval,{apply(fn,self,argv) {
        assert.equal(self,global,path);
        assert.deepEqual(Array.from(argv),[expression],path);
        step("guest","evaluating");
        guestIterator = Reflect.apply(fn,self,argv);
        assert.equal(Object.getPrototypeOf(guestIterator),foreign,path);
        step("evaluating",trace?"resume":"complete");
        return guestIterator;
      }});
      return Object.freeze({__proto__:null,global});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  if (trace) {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
      step("initial","invalid");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(args[2],"next method called on incompatible String Iterator",path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(localError.constructor,ctx.TypeError,path);
      step("caught","ready");
      return out;
    }});
    home.next = new Proxy(home.next,{apply(fn,self,args) {
      assert.equal(args.length,0,path);
      if (phase==="invalid") {
        assert.equal(self,home,path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          localError = error;
          step("invalid","caught");
          throw error;
        }
        assert.fail(path);
      }
      step("resume","compare");
      assert.equal(self,guestIterator,path);
      result = Reflect.apply(fn,self,args);
      return result;
    }});
    ctx.assert.deepEqual = new Proxy(ctx.assert.deepEqual,{apply(fn,self,args) {
      step("compare","comparing");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],result,path);
      assert.notEqual(args[0],args[1],path);
      for (const value of args) record(value);
      const out = Reflect.apply(fn,self,args);
      step("comparing","complete");
      return out;
    }});
  }
  return () => step("complete","finished");
}
