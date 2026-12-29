import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const file = "test/built-ins/TypedArray/prototype/set/typedarray-arg-set-values-same-buffer-other-type.js";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export function typedMixedSetProfile(path) {
  if (path === file) return "typedMixedSet";
}

export function typedMixedSetMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedMixedSetProfile(path),path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["TypedArray"],["testTypedArray.js","compareArray.js"],
      Array.from(helpers.keys())],path);
}

export function typedMixedSetPlan(row,source,harness,profile) {
  typedMixedSetMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  return ctx => observe(ctx,row.path);
}

const original = [1,2,3,4,5,6,7,8];
const bytes = v => Array.from(new Uint8Array(v.buffer));

// Form an independent reference image in the host, reading both source
// numbers before assigning any destination lane. Never use TypedArray.set
// to compute the expected answer.
function image(C,Other) {
  const D = globalThis[C.name], S = globalThis[Other.name];
  const dst = new D(original);
  const src = new S(dst.buffer,0,2);
  src[0] = 42;
  const from = Array.from(src), before = bytes(dst);
  dst[1] = from[0];
  dst[2] = from[1];
  return {from,before,after:bytes(dst),values:Array.from(dst)};
}

function observe(ctx,path) {
  const roster = factoryRoster(ctx,false,false,true);
  const seen = new Set();
  const little = new Uint8Array(new Uint16Array([1]).buffer)[0] !== 0;
  let active, visits = 0, helpers = 0;
  function phase(stage) {
    assert.equal(active?.stage,stage,path);
    active.stage++;
    return active;
  }
  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      const {C,Other,model,name} = phase(1);
      assert.equal(args.length,2,path);
      const [src,offset] = args;
      assert.equal(offset,1,path);
      assert.notEqual(self,src,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(Object.getPrototypeOf(src),Other.prototype,path);
      assert.equal(self.buffer,src.buffer,path);
      assert.equal(Object.getPrototypeOf(self.buffer),ctx.ArrayBuffer.prototype,path);
      assert.ok(!seen.has(self.buffer),path);
      seen.add(self.buffer);
      assert.deepEqual([self.byteOffset,self.length,src.byteOffset,src.length],[0,8,0,2],path);
      assert.equal(self.byteLength,self.buffer.byteLength,path);
      assert.equal(Boolean(self.buffer.resizable),/make(Resizable|Grown|Shrunk)ArrayBuffer$/.test(name),path);
      assert.deepEqual(bytes(self),model.before,path);
      assert.deepEqual(Array.from(src),model.from,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.deepEqual(bytes(self),model.after,path);
      assert.deepEqual(Array.from(self),model.values,path);
      active.view = self;
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const {view,model,C} = phase(2);
      assert.equal(args.length,2,path);
      assert.equal(args[0],view,path);
      assert.equal(args[1],ctx.expected[C.name],path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),model.values,path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      phase(3);
      assert.deepEqual(Array.from(args),[undefined,undefined,"sample.set(...) return value"],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      assert.equal(new Script("isLittleEndian").runInContext(ctx),little,path);
      assert.equal(ctx.expected,little ? ctx.expectedLittleEndian : ctx.expectedBigEndian,path);
      const cb = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const {ctor:C,name} = roster[visits++];
          assert.equal(active,undefined,path);
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,name,path);
          const Other = C === ctx.Float32Array ? ctx.Float64Array : ctx.Float32Array;
          active = {C,Other,name,model:image(C,Other),stage:0};
          const make = new Proxy(pair[1],{
            apply(bound,that,inputs) {
              phase(0);
              assert.equal(inputs.length,1,path);
              assert.ok(Array.isArray(inputs[0]),path);
              assert.deepEqual(Array.from(inputs[0]),original,path);
              return Reflect.apply(bound,that,inputs);
            }
          });
          // The ternary compares TA by identity, so do not wrap C.
          const result = Reflect.apply(body,receiver,[C,make]);
          phase(4);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[cb,...args.slice(1)]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([helpers,visits,seen.size],[1,roster.length,roster.length],path);
  };
}
