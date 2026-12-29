import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const rooted = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/buffer-arg\/typedarray-backed-by-sharedarraybuffer\.js$/;
const derived = "test/built-ins/TypedArrayConstructors/ctors/no-species.js";

export function typedCtorBackedProfile(path) {
  if (rooted.test(path)) return "typedCtorBacked";
  if (path === derived) return "typedCtorSubclass";
}

export function typedCtorBackedMetadata(row,profile) {
  assert.ok(profile && profile === typedCtorBackedProfile(row.path),row.path);
  const shared = profile === "typedCtorBacked";
  const features = shared ? [...(rooted.exec(row.path)[1] ? ["BigInt"] : []),"SharedArrayBuffer","TypedArray"]
    : ["TypedArray","ArrayBuffer","Symbol.species"];
  const includes = shared ? ["testTypedArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedCtorBackedPlan(row,source,harness,profile) {
  typedCtorBackedMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => profile === "typedCtorBacked" ? shared(ctx,row.path,!!rooted.exec(row.path)[1])
    : subclass(ctx,row.path);
}

function buffers(ctx,onRead) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const original = Object.getOwnPropertyDescriptor(proto,"buffer");
  const backing = view => Reflect.apply(original.get,view,[]);
  Object.defineProperty(proto,"buffer",{...original,get() {
    const result = backing(this);
    onRead(this,result);
    return result;
  }});
  return backing;
}

function fresh(ctx,path,buffers,block,expected) {
  assert.equal(Object.getPrototypeOf(block),ctx.ArrayBuffer.prototype,path);
  assert.equal(block.byteLength,expected,path);
  assert.equal(block.resizable,false,path);
  assert.equal(buffers.has(block),false,path);
  buffers.add(block);
}

// Observe every nested callback. Neither callback invokes its bound
// factory. Include every factory actually present, immutable or otherwise.
function shared(ctx,path,big) {
  factoryRoster(ctx,big,false,true);
  const kinds = big ? [ctx.BigInt64Array,ctx.BigUint64Array]
    : [ctx.Int8Array,ctx.Uint8Array,ctx.Int16Array,ctx.Uint16Array,ctx.Int32Array,ctx.Uint32Array];
  const N = big ? 8 : 4;
  const roster = Array.from(ctx.typedArrayCtorArgFactories).flatMap(factory =>
    kinds.map(C => ({C,name:"bound " + factory.name})));
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const sharedBlocks = ctx.SharedArrayBuffer;
  const outputs = new WeakSet();
  let sab, outer, inner, entries = 0, groups = 0, checks = 0;
  const backing = buffers(ctx,(view,block) => {
    assert.equal(view,inner.view,path);
    assert.equal(block,inner.block,path);
    assert.equal(++inner.reads,1,path);
  });
  ctx.SharedArrayBuffer = new Proxy(sharedBlocks,{
    construct(C,args,target) {
      assert.equal(target,ctx.SharedArrayBuffer,path);
      assert.equal(sab,undefined,path);
      assert.deepEqual(Array.from(args),[N],path);
      sab = Reflect.construct(C,args,C);
      assert.equal(Object.getPrototypeOf(sab),C.prototype,path);
      assert.equal(sab.byteLength,N,path);
      assert.equal(sab.growable,false,path);
      Object.defineProperty(sab,"constructor",{configurable:true,get() {
        assert.fail("unexpected source buffer constructor read: " + path);
      }});
      return sab;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(inner.reads,1,path);
      assert.equal(++inner.checks,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.ArrayBuffer,path);
      assert.equal(args[1],ctx.ArrayBuffer,path);
      assert.equal(args[2],"TypedArray of SharedArrayBuffer-backed TypedArray is ArrayBuffer-backed",path);
      ++checks;
      return Reflect.apply(fn,self,args);
    }
  });
  function ctor(visit,source) {
    const wrapper = new Proxy(visit.C,{
      construct(C,args,target) {
        assert.equal(target,wrapper,path);
        assert.equal(visit.view,undefined,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],source ? sab : outer.view,path);
        const value = Reflect.construct(C,args,C);
        const n = source ? N/C.BYTES_PER_ELEMENT : outer.view.length;
        assert.equal(Object.getPrototypeOf(value),C.prototype,path);
        assert.equal(value.length,n,path);
        assert.equal(value.byteOffset,0,path);
        for (let i=0;i<n;i++) assert.equal(value[i],big ? 0n : 0,path);
        visit.block = backing(value);
        if (source) assert.equal(visit.block,sab,path);
        else fresh(ctx,path,outputs,visit.block,n*C.BYTES_PER_ELEMENT);
        return visit.view = value;
      }
    });
    return wrapper;
  }
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      const source = !outer;
      assert.ok(sab && !inner,path);
      if (source) assert.equal(++entries,1,path);
      else {
        assert.ok(outer.view,path);
        assert.equal(++outer.groups,1,path);
        ++groups;
      }
      assert.equal(args.length,big ? 1 : 2,path);
      if (!big) assert.deepEqual(Array.from(args[1]),kinds,path);
      let i = 0;
      args[0] = new Proxy(args[0],{
        apply(body,that,params) {
          const {C,name} = roster[i++];
          assert.equal(params.length,2,path);
          assert.equal(params[0],C,path);
          assert.equal(params[1].name,name,path);
          const state = {C,reads:0,checks:0,groups:0};
          if (source) outer = state;
          else inner = state;
          const out = Reflect.apply(body,that,[ctor(state,source),new Proxy(params[1],{
            apply() { assert.fail("unused helper argument was called: " + path); }
          })]);
          assert.equal(out,undefined,path);
          assert.ok(state.view,path);
          if (source) {
            assert.equal(state.groups,1,path);
            outer = undefined;
          } else {
            assert.equal(state.checks,1,path);
            assert.equal(state.reads,1,path);
            inner = undefined;
          }
          return out;
        }
      });
      const result = Reflect.apply(fn,self,args);
      assert.equal(i,roster.length,path);
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([entries,groups,checks],[1,roster.length,roster.length**2],path);
    assert.deepEqual(Array.from(new ctx.Uint8Array(sab)),Array(N).fill(0),path);
  };
}

// A separate realm traces super(newTarget), the two typed constructors
// and the two property reads. Restore the global intrinsic as soon as
// super returns so the identity asserted by the Script is unchanged.
function subclass(ctx,path) {
  const AB = ctx.ArrayBuffer, U = ctx.Uint8Array, I = ctx.Int8Array;
  let derived, block, donor, result, target, reads = 0, calls = 0;
  const backing = buffers(ctx,(view,buffer) => {
    assert.equal(view,result,path);
    assert.equal(buffer,target,path);
    assert.equal(++reads,calls+1,path);
  });
  ctx.ArrayBuffer = new Proxy(AB,{
    construct(C,args,newTarget) {
      assert.equal(derived,undefined,path);
      assert.equal(Object.getPrototypeOf(newTarget),ctx.ArrayBuffer,path);
      assert.equal(Object.getPrototypeOf(newTarget.prototype),C.prototype,path);
      assert.deepEqual(Array.from(args),[1024],path);
      const d = Object.getOwnPropertyDescriptor(newTarget,ctx.Symbol.species);
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.set,undefined,path);
      Object.defineProperty(newTarget,ctx.Symbol.species,{...d,get() {
        assert.fail("unexpected species lookup: " + path);
      }});
      derived = newTarget;
      block = Reflect.construct(C,args,newTarget);
      assert.equal(Object.getPrototypeOf(block),derived.prototype,path);
      assert.equal(block.byteLength,1024,path);
      assert.equal(block.resizable,false,path);
      ctx.ArrayBuffer = AB;
      return block;
    }
  });
  ctx.Uint8Array = new Proxy(U,{
    construct(C,args,newTarget) {
      assert.equal(newTarget,ctx.Uint8Array,path);
      assert.equal(donor,undefined,path);
      assert.ok(block,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],block,path);
      donor = Reflect.construct(C,args,C);
      assert.equal(backing(donor),block,path);
      assert.equal(donor.length,1024,path);
      assert.equal(donor.byteOffset,0,path);
      return donor;
    }
  });
  ctx.Int8Array = new Proxy(I,{
    construct(C,args,newTarget) {
      assert.equal(newTarget,ctx.Int8Array,path);
      assert.equal(result,undefined,path);
      assert.ok(donor,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],donor,path);
      result = Reflect.construct(C,args,C);
      target = backing(result);
      assert.equal(result.length,1024,path);
      assert.equal(result.byteOffset,0,path);
      assert.equal(Object.getPrototypeOf(result),I.prototype,path);
      fresh(ctx,path,new WeakSet([block]),target,1024);
      assert.deepEqual(Array.from(result),Array(1024).fill(0),path);
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(reads,++calls,path);
      assert.equal(args.length,2,path);
      const expected = [AB.prototype,AB][calls-1];
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([reads,calls],[2,2],path);
    const values = new Script("[throwOnGrossBufferConstruction, GrossBuffer, grossBuf, grossTA, mysteryTA]")
      .runInContext(ctx,{timeout:1000});
    for (const [i,value] of [true,derived,block,donor,result].entries()) assert.equal(values[i],value,path);
  };
}
