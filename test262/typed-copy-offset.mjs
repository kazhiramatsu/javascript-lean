import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

export function typedCopyOffsetProfile(path) {
  if (path === "test/built-ins/TypedArray/prototype/copyWithin/byteoffset.js") return "typedCopyOffset";
}

export function typedCopyOffsetMetadata(row,profile) {
  assert.ok(profile && profile === typedCopyOffsetProfile(row.path),row.path);
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray"],includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedCopyOffsetPlan(row,source,harness,profile) {
  typedCopyOffsetMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const file of row.harness) assert.equal(sha256(harness.get(file)),helpers.get(file),file);
  return ctx => observe(ctx,row.path);
}

// Instrument a second fresh realm. The argument factory remains bound
// to the original constructor. Only the callback's explicit new calls
// pass through this observer. Compare all bytes without assuming endian.
function observe(ctx,path) {
  const roster = factoryRoster(ctx,false,false,true);
  const start = [0,1,2,3], full = [0,1,2,1], part = full.slice(1);
  const proto = ctx.TypedArray.prototype;
  const image = a => Array.from(new ctx.Uint8Array(a.buffer));
  let tests = 0, count = 0, s;
  proto.copyWithin = new Proxy(proto.copyWithin,{
    apply(fn,self,args) {
      assert.equal(s.phase,"copy",path);
      assert.equal(self,s.alias,path);
      assert.deepEqual(Array.from(args),[2,0],path);
      const old = image(self);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,s.alias,path);
      const width = s.ctor.BYTES_PER_ELEMENT;
      const changed = old.slice(0,3*width).concat(old.slice(width,2*width));
      assert.deepEqual(image(self),changed,path);
      assert.deepEqual(image(s.parent),changed,path);
      s.phase = "alias";
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const alias = s.phase === "alias";
      if (!alias) assert.equal(s.phase,"full",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],alias ? s.alias : s.parent,path);
      assert.deepEqual(Array.from(args[0]),alias ? part : full,path);
      assert.deepEqual(Array.from(args[1]),alias ? part : full,path);
      assert.equal(args[2],alias ? "copyWithin should respect typedarray's byteOffset" :
        "underlying arraybuffer should have been updated",path);
      s.phase = alias ? "full" : "done";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(helper,self,args) {
      assert.equal(++tests,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(callback,receiver,pair) {
          const {ctor,name} = roster[count++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],ctor,path);
          assert.equal(pair[1].name,name,path);
          s = {phase:"factory",ctor};
          pair[1] = new Proxy(pair[1],{
            apply(make,that,a) {
              assert.equal(s.phase,"factory",path);
              assert.equal(a.length,1,path);
              assert.equal(Object.getPrototypeOf(a[0]),ctx.Array.prototype,path);
              assert.deepEqual(Array.from(a[0]),start,path);
              s.source = Reflect.apply(make,that,a);
              s.phase = "parent";
              return s.source;
            }
          });
          pair[0] = new Proxy(ctor,{
            construct(C,a,target) {
              assert.equal(target,pair[0],path);
              const width = C.BYTES_PER_ELEMENT;
              if (s.phase === "parent") {
                assert.equal(a.length,1,path);
                assert.equal(a[0],s.source,path);
                const parent = s.parent = Reflect.construct(C,a,C);
                assert.equal(Object.getPrototypeOf(parent),C.prototype,path);
                assert.deepEqual([parent.byteOffset,parent.byteLength],[0,4*width],path);
                assert.deepEqual(Array.from(parent),start,path);
                s.phase = "window";
                return parent;
              }
              assert.equal(s.phase,"window",path);
              assert.equal(a.length,2,path);
              assert.equal(a[0],s.parent.buffer,path);
              assert.equal(a[1],width,path);
              const alias = s.alias = Reflect.construct(C,a,C);
              assert.notEqual(alias,s.parent,path);
              assert.equal(Object.getPrototypeOf(alias),C.prototype,path);
              assert.equal(alias.buffer,s.parent.buffer,path);
              assert.deepEqual([alias.byteOffset,alias.byteLength],[width,3*width],path);
              assert.deepEqual(Array.from(alias),start.slice(1),path);
              s.phase = "copy";
              return alias;
            }
          });
          const result = Reflect.apply(callback,receiver,pair);
          assert.equal(s.phase,"done",path);
          s = undefined;
          return result;
        }
      });
      return Reflect.apply(helper,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([tests,count],[1,roster.length],path);
    assert.equal(s,undefined,path);
  };
}
