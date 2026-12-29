import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const file = /^test\/built-ins\/TypedArray\/prototype\/slice\/(BigInt\/)?set-values-from-different-ctor-type\.js$/;

export function typedSliceCastProfile(path) {
  if (file.test(path)) return "typedSliceCast";
}

export function typedSliceCastMetadata(row,profile) {
  assert.ok(profile && profile === typedSliceCastProfile(row.path),row.path);
  const big = !!file.exec(row.path)[1];
  const features = [...(big ? ["BigInt"] : []),"Symbol.species","TypedArray"];
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedSliceCastPlan(row,source,harness,profile) {
  typedSliceCastMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const file of row.harness) assert.equal(sha256(harness.get(file)),helpers.get(file),file);
  return ctx => observe(ctx,row.path,!!file.exec(row.path)[1]);
}

// The original script runs independently. Leave callback constructor
// identities untouched so === uses the original intrinsic objects.
function observe(ctx,path,big) {
  const roster = factoryRoster(ctx,big);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const values = [42,43,44].map(big ? BigInt : Number);
  const key = ctx.Symbol.species;
  const bytes = view => Array.from(new ctx.Uint8Array(view.buffer));
  const pivot = big ? ctx.BigInt64Array : ctx.Int8Array;
  const alternate = big ? ctx.BigUint64Array : ctx.Uint8Array;
  let tests = 0, count = 0, s, shared;
  function property(o,k) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,true],path);
    return d;
  }
  ctx.TypedArray.prototype.slice = new Proxy(ctx.TypedArray.prototype.slice,{
    apply(fn,self,args) {
      assert.equal(s.phase,"slice",path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),s.ctor.prototype,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.buffer.byteLength,values.length*s.ctor.BYTES_PER_ELEMENT,path);
      assert.deepEqual(Array.from(self),values,path);
      const saved = bytes(self);
      const holder = property(self,"constructor").value;
      assert.equal(Object.getPrototypeOf(holder),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(holder),[key],path);
      const original = property(holder,key);
      assert.equal(original.value,s.other,path);
      assert.notEqual(s.other,s.ctor,path);
      s.phase = "constructor";
      const wrapper = new Proxy(s.other,{
        construct(C,params,newTarget) {
          assert.equal(newTarget,wrapper,path);
          assert.equal(s.phase,"constructor",path);
          assert.deepEqual(Array.from(params),[values.length],path);
          const result = Reflect.construct(C,params,C);
          assert.equal(Object.getPrototypeOf(result),s.other.prototype,path);
          assert.equal(result.length,values.length,path);
          assert.equal(result.byteOffset,0,path);
          assert.equal(result.buffer.resizable,false,path);
          assert.notEqual(result.buffer,self.buffer,path);
          assert.deepEqual(bytes(result),Array(values.length*C.BYTES_PER_ELEMENT).fill(0),path);
          s.phase = "copy";
          s.result = result;
          return result;
        }
      });
      Object.defineProperty(holder,key,{...original,value:wrapper});
      let result;
      try { result = Reflect.apply(fn,self,args); }
      finally { Object.defineProperty(holder,key,original); }
      assert.equal(s.phase,"copy",path);
      assert.equal(result,s.result,path);
      assert.equal(result.constructor,s.other,path);
      assert.equal(result.length,values.length,path);
      assert.deepEqual(Array.from(result),values,path);
      assert.deepEqual(bytes(self),saved,path);
      s.source = self;
      s.phase = "compare";
      return result;
    }
  });
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.result,path);
      assert.equal(args[1],shared,path);
      assert.deepEqual(Array.from(shared),values,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      s.phase = "assert";
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.equal(s.phase,"assert",path);
      assert.deepEqual(Array.from(args),[true,"values are set"],path);
      s.phase = "buffers";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(fn,self,args) {
      assert.equal(s.phase,"buffers",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],s.result.buffer,path);
      assert.equal(args[1],s.source.buffer,path);
      assert.equal(args[2],"creates a new buffer",path);
      s.phase = "identity";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(s.phase,"identity",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],s.other,path);
      assert.equal(args[1],s.other,path);
      assert.equal(args[2],"used the custom ctor",path);
      s.phase = "done";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++tests,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[count++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          s = {phase:"factory",ctor:row.ctor,other:row.ctor === pivot ? alternate : pivot};
          pair[1] = new Proxy(pair[1],{
            apply(make,target,inputs) {
              assert.equal(s.phase,"factory",path);
              assert.equal(inputs.length,1,path);
              assert.equal(Object.getPrototypeOf(inputs[0]),ctx.Array.prototype,path);
              shared ??= inputs[0];
              assert.equal(inputs[0],shared,path);
              assert.deepEqual(Array.from(shared),values,path);
              const argument = Reflect.apply(make,target,inputs);
              s.phase = "slice";
              return argument;
            }
          });
          const result = Reflect.apply(body,receiver,pair);
          assert.equal(s.phase,"done",path);
          s = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([tests,count],[1,roster.length],path);
    assert.equal(s,undefined,path);
  };
}
