import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/set/BigInt/typedarray-arg-target-out-of-bounds.js",{big:true}],
  ["test/built-ins/TypedArray/prototype/set/typedarray-arg-target-out-of-bounds.js",{big:false}],
]);

export function typedSetRetryProfile(path) {
  if (cases.has(path)) return "typedSetRetry";
}

export function typedSetRetryMetadata(row,profile) {
  assert.ok(profile === "typedSetRetry" && cases.has(row.path),row.path);
  const features = cases.get(row.path).big ? ["BigInt","TypedArray","resizable-arraybuffer"] : ["TypedArray","resizable-arraybuffer"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],
      ["assert.js","sta.js","testTypedArray.js"]],row.path);
}

export function typedSetRetryPlan(row,source,harness,profile) {
  typedSetRetryMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,cases.get(row.path));
}

function observe(ctx,path,{big}) {
  const roster = factoryRoster(ctx,big,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  let count = 0, helpers = 0, tests = 0, s;
  const methods = ["TypedArray.prototype.set","ArrayBuffer.prototype.resize"];
  const zeros = bytes => Array(bytes).fill(0);
  const bytes = target => Array.from(new ctx.Uint8Array(target));
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      if (!helpers) {
        assert.deepEqual(Array.from(args),["function","function","implements "+methods[tests++]],path);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(s.phase,"resize",path);
      assert.equal(self,s.target.buffer,path);
      assert.deepEqual(Array.from(args),[3*s.width],path);
      s.phase = "resized";
      try {
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
      } catch (error) {
        if (Object.getPrototypeOf(error) !== ctx.RangeError.prototype) throw error;
        s.unavailable = true;
        throw error;
      }
    }
  });
  ctx.TypedArray.prototype.set = new Proxy(ctx.TypedArray.prototype.set,{
    apply(fn,self,args) {
      assert.equal(s.phase,"set",path);
      assert.equal(self,s.target,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.source,path);
      assert.equal(args[1],0,path);
      const size = (s.unavailable ? 4 : 3)*s.width;
      assert.equal(s.target.length,s.unavailable ? 4 : 0,path);
      assert.deepEqual(bytes(s.target.buffer),zeros(size),path);
      assert.deepEqual(bytes(s.source.buffer),zeros(4*s.width),path);
      let result;
      try {
        result = Reflect.apply(fn,self,args);
      } catch (error) {
        assert.ok(!s.unavailable,path);
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.deepEqual(bytes(s.target.buffer),zeros(size),path);
        s.raised = error;
        s.phase = "typeError";
        throw error;
      }
      assert.ok(s.unavailable,path);
      assert.equal(result,undefined,path);
      assert.deepEqual(bytes(s.target.buffer),zeros(size),path);
      s.phase = "sentinel";
      return result;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(s.phase,"resized",path);
      const expected = s.unavailable ? ctx.Test262Error : ctx.TypeError;
      assert.equal(args[0],expected,path);
      assert.equal(args.length,2,path);
      s.phase = "set";
      args[1] = new Proxy(args[1],{
        apply(callback,receiver,values) {
          try {
            return Reflect.apply(callback,receiver,values);
          } catch (error) {
            assert.equal(Object.getPrototypeOf(error),expected.prototype,path);
            if (s.unavailable) {
              assert.equal(s.phase,"sentinel",path);
              assert.equal(error.message,"The `set` operation completed successfully.",path);
            } else {
              assert.equal(s.phase,"typeError",path);
              assert.equal(error,s.raised,path);
            }
            s.phase = "caught";
            throw error;
          }
        }
      });
      const value = Reflect.apply(fn,self,args);
      assert.equal(s.phase,"caught",path);
      s.phase = "done";
      return value;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(tests,2,path);
      assert.equal(++helpers,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[count++];
          const C = row.ctor;
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,row.name,path);
          s = {width:C.BYTES_PER_ELEMENT,phase:"target",unavailable:false};
          const ctor = new Proxy(C,{
            construct(fn,inputs) {
              const target = s.phase === "target";
              if (!target) assert.equal(s.phase,"source",path);
              assert.equal(inputs.length,target ? 3 : 1,path);
              if (target) assert.deepEqual(Array.from(inputs).slice(1),[0,4],path);
              const ab = inputs[0];
              assert.equal(Object.getPrototypeOf(ab),ctx.ArrayBuffer.prototype,path);
              assert.equal(ab.resizable,target,path);
              assert.equal(ab.byteLength,4*s.width,path);
              assert.equal(ab.maxByteLength,4*s.width,path);
              assert.deepEqual(bytes(ab),zeros(4*s.width),path);
              const view = Reflect.construct(fn,inputs,fn);
              assert.equal(view.buffer,ab,path);
              assert.equal(view.length,4,path);
              assert.equal(view.byteOffset,0,path);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              if (target) {
                s.target = view;
                s.phase = "source";
              } else {
                assert.notEqual(ab,s.target.buffer,path);
                s.source = view;
                s.phase = "resize";
              }
              return view;
            }
          });
          const out = Reflect.apply(body,receiver,[ctor,pair[1]]);
          assert.equal(s.phase,"done",path);
          s = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,count,tests],[1,roster.length,2],path);
  };
}
