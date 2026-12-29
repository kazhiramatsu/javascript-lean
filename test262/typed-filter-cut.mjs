import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/filter\/(BigInt\/)?callbackfn-(detachbuffer|shrink)(-kept-undefined)?\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (!hit) return;
  const big = !!hit[1], shrink = hit[2] === "shrink", abrupt = !!hit[3];
  if (shrink && !abrupt || abrupt && !big) return;
  const profile = shrink ? "typedFilterDraftShrink" : abrupt ? "typedFilterDraftDetach" : "typedFilterDetach";
  const includes = [...(shrink ? [] : ["detachArrayBuffer.js"]),"testTypedArray.js",
    ...(abrupt ? [] : ["compareArray.js"])];
  const features = [...(big ? ["BigInt"] : []),"TypedArray",...(shrink ? ["resizable-arraybuffer"] : [])];
  return {big,shrink,abrupt,profile,includes,features};
}

export function typedFilterCutProfile(path) {
  return script(path)?.profile;
}

export function typedFilterCutMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const {features,includes} = spec;
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedFilterCutPlan(row,source,harness,profile) {
  typedFilterCutMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec);
}

function observe(ctx,path,{big,shrink,abrupt}) {
  const roster = factoryRoster(ctx,big,shrink,!shrink);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const zero = big ? 0n : 0;
  const seed = abrupt ? [1n,2n,3n] : [zero,zero];
  const n = seed.length, output = big && !abrupt ? 1 : n;
  const floats = [ctx.Float64Array,ctx.Float32Array,...(ctx.Float16Array ? [ctx.Float16Array] : [])];
  if (!big) assert.deepEqual(Array.from(ctx.floatArrayConstructors),floats,path);
  const fresh = new Set();
  let calls = 0, cursor = 0, active;
  function reserve(x) {
    assert.ok(!fresh.has(x),path);
    fresh.add(x);
  }

  // All hooks run in the second realm. Observe exactly the action in the first
  // callback. A helper may resize an unrelated buffer while preparing the seed.
  const host = shrink ? ctx.ArrayBuffer.prototype : ctx;
  const action = shrink ? "resize" : "$DETACHBUFFER";
  host[action] = new Proxy(host[action],{
    apply(fn,self,args) {
      const current = active?.current;
      if (!current && shrink) return Reflect.apply(fn,self,args);
      assert.ok(current && current.inCallback && current.count === 0,path);
      assert.equal(current.cuts++,0,path);
      assert.equal(args.length,1,path);
      const {buffer,width} = current;
      assert.equal(shrink ? self : args[0],buffer,path);
      if (shrink) assert.equal(args[0],width,path);
      assert.equal(buffer.byteLength,width*n,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(buffer.detached,!shrink,path);
      assert.equal(buffer.byteLength,shrink ? width : 0,path);
      return result;
    }
  });

  // Transfer the native species getter and capture the fresh destination
  // before its first write, including the otherwise unobservable failed copy.
  function relay(self,C,state) {
    const species = ctx.Symbol.species;
    assert.ok(!Object.hasOwn(self,"constructor") && !Object.hasOwn(C,species),path);
    Object.defineProperty(self,"constructor",{configurable:true,get() {
      assert.equal(this,self,path);
      assert.deepEqual([state.phase++,state.count,state.inCallback],[0,n,false],path);
      const ctor = Reflect.get(Object.getPrototypeOf(self),"constructor",this);
      assert.equal(ctor,C,path);
      return ctor;
    }});
    Object.defineProperty(C,species,{configurable:true,get() {
      assert.equal(this,C,path);
      assert.equal(state.phase++,1,path);
      const ctor = Reflect.get(Object.getPrototypeOf(C),species,this);
      assert.equal(ctor,C,path);
      const proxy = new Proxy(ctor,{
        construct(target,args,newTarget) {
          assert.equal(state.phase++,2,path);
          assert.equal(newTarget,proxy,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],output,path);
          const result = Reflect.construct(target,args,target);
          reserve(result);
          reserve(result.buffer);
          assert.equal(Object.getPrototypeOf(result),C.prototype,path);
          assert.deepEqual(Array.from(result),Array(output).fill(zero),path);
          state.result = result;
          return result;
        }
      });
      return proxy;
    }});
    return () => {delete C[species]; delete self.constructor;};
  }

  const proto = ctx.TypedArray.prototype;
  proto.filter = new Proxy(proto.filter,{
    apply(fn,self,args) {
      const C = active.ctor, width = C.BYTES_PER_ELEMENT, buffer = self.buffer;
      reserve(self);
      reserve(buffer);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(active.created,!shrink,path);
      assert.equal(args.length,1,path);
      assert.deepEqual(Array.from(self),seed,path);
      assert.equal(buffer.byteLength,width*n,path);
      assert.equal(self.byteOffset,0,path);
      if (shrink) {
        assert.equal(active.fixed,active.filters === 1,path);
        assert.equal(buffer.resizable,true,path);
        assert.equal(buffer.maxByteLength,width*n,path);
      }
      active.filters++;
      const state = active.current = {count:0,phase:0,inCallback:false,cuts:0,buffer,width};
      const reset = relay(self,C,state);
      args[0] = new Proxy(args[0],{
        apply(cb,that,input) {
          const i = state.count;
          assert.equal(that,undefined,path);
          assert.ok(i < n && !state.inCallback,path);
          assert.equal(input.length,3,path);
          assert.equal(input[2],self,path);
          assert.equal(input[1],i,path);
          assert.equal(input[0],i === 0 ? seed[0] : undefined,path);
          assert.equal(state.phase,0,path);
          state.inCallback = true;
          const keep = Reflect.apply(cb,that,input);
          assert.equal(keep,!big || abrupt || i === 0,path);
          assert.equal(state.cuts,1,path);
          assert.equal(self.length,shrink && !active.fixed ? 1 : 0,path);
          state.inCallback = false;
          state.count++;
          return keep;
        }
      });
      let result, failure;
      try {
        result = Reflect.apply(fn,self,args);
      } catch (err) {
        failure = err;
      } finally {
        reset();
        active.current = undefined;
      }
      assert.deepEqual([state.count,state.cuts,state.phase],[n,1,3],path);
      if (abrupt) {
        assert.equal(failure?.constructor,ctx.TypeError,path);
        assert.equal(failure.message,"Cannot convert undefined to a BigInt",path);
        assert.deepEqual(Array.from(state.result),[1n,0n,0n],path);
        throw failure;
      }
      assert.equal(failure,undefined,path);
      assert.equal(result,state.result,path);
      assert.deepEqual(Array.from(result),big ? [0n] : [0,floats.includes(C) ? NaN : 0],path);
      return result;
    }
  });

  if (shrink) {
    ctx.Array.prototype.forEach = new Proxy(ctx.Array.prototype.forEach,{
      apply(fn,self,args) {
        if (!active) return Reflect.apply(fn,self,args);
        assert.equal(active.outer++,0,path);
        assert.equal(args.length,1,path);
        assert.deepEqual(Array.from(self),[false,true],path);
        let j = 0;
        args[0] = new Proxy(args[0],{
          apply(cb,that,triple) {
            assert.equal(that,undefined,path);
            assert.equal(triple.length,3,path);
            assert.equal(triple[2],self,path);
            assert.equal(triple[1],j,path);
            assert.equal(triple[0],j === 1,path);
            active.fixed = triple[0];
            const result = Reflect.apply(cb,that,triple);
            assert.equal(active.filters,++j,path);
            return result;
          }
        });
        const out = Reflect.apply(fn,self,args);
        assert.equal(j,2,path);
        return out;
      }
    });
  }

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,shrink ? 3 : 4,path);
      assert.equal(args[1],null,path);
      if (!shrink) assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args.at(-1)),[shrink ? "passthrough" : "immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,created:false,filters:0,outer:0};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.ok(!shrink && !active.created,path);
              active.created = true;
              assert.equal(input.length,1,path);
              if (abrupt) {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),seed,path);
              } else assert.equal(input[0],n,path);
              return Reflect.apply(make,receiver,input);
            }
          });
          const out = Reflect.apply(body,that,[pair[0],factory]);
          assert.equal(active.created,!shrink,path);
          assert.equal(active.filters,shrink ? 2 : 1,path);
          assert.equal(active.outer,shrink ? 1 : 0,path);
          active = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
