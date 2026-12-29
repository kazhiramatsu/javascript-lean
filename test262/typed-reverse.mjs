import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/reverse\/(BigInt\/)?(returns-original-object|reverts)\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (!hit) return;
  const big = !!hit[1], views = hit[2] === "reverts";
  return {big,views,profile:views ? "typedReverseViews" : "typedReverse"};
}

export function typedReverseProfile(path) {
  return script(path)?.profile;
}

export function typedReverseMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const features = [...(spec.big ? ["BigInt"] : []),"TypedArray"];
  const includes = ["testTypedArray.js",...(spec.views ? ["compareArray.js"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedReversePlan(row,source,harness,profile) {
  typedReverseMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec);
}

function observe(ctx,path,{big,views}) {
  const roster = factoryRoster(ctx,big,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const proto = ctx.TypedArray.prototype;
  let buffer, active, visits = 0, calls = 0;
  const used = new Set();
  const allBytes = () => Array.from(new ctx.Uint8Array(buffer));
  const zero = Array(64).fill(0);
  const expectedRows = [[42,43,2,1,7],[7,17,1,0,42]].map(row => big ? row.map(BigInt) : row);

  // The only source allocation of the backing buffer is outside the helper.
  const original = ctx.ArrayBuffer;
  const reserve = new Proxy(original,{
    construct(C,args,newTarget) {
      assert.equal(newTarget,reserve,path);
      assert.equal(buffer,undefined,path);
      assert.equal(calls,0,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],64,path);
      buffer = Reflect.construct(C,args,C);
      assert.equal(buffer.resizable,false,path);
      assert.deepEqual(allBytes(),zero,path);
      return buffer;
    }
  });
  ctx.ArrayBuffer = reserve;

  function constructor(C) {
    const relay = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,relay,path);
        const i = active.created.length;
        assert.ok(i < 2,path);
        assert.equal(active.reversed,views ? 0 : i,path);
        assert.equal(args.length,views || i ? 3 : 2,path);
        assert.equal(args[0],buffer,path);
        assert.equal(args[1],0,path);
        const size = views ? 4+i : i ? 0 : 64/C.BYTES_PER_ELEMENT;
        if (args.length === 3) assert.equal(args[2],size,path);
        const obj = Reflect.construct(target,args,target);
        assert.ok(!used.has(obj),path);
        used.add(obj);
        assert.equal(Object.getPrototypeOf(obj),C.prototype,path);
        assert.equal(obj.buffer,buffer,path);
        assert.equal(obj.byteOffset,0,path);
        assert.equal(obj.length,size,path);
        active.created.push(obj);
        return obj;
      }
    });
    return relay;
  }

  if (views) {
    ctx.compareArray = new Proxy(ctx.compareArray,{
      apply(fn,self,args) {
        const j = active.compared++;
        assert.equal(active.reversed,Math.floor(j/2)+1,path);
        const obj = active.created[[0,1,1,0][j]];
        assert.equal(args.length,2,path);
        assert.equal(args[0],obj,path);
        assert.ok(Array.isArray(args[1]),path);
        const row = active.after.slice(0,obj.length);
        assert.deepEqual(Array.from(obj),row,path);
        assert.deepEqual(Array.from(args[1]),row,path);
        const pass = Reflect.apply(fn,self,args);
        assert.equal(pass,true,path);
        return pass;
      }
    });
  }

  proto.reverse = new Proxy(proto.reverse,{
    apply(fn,self,args) {
      const i = active.reversed++;
      assert.equal(self,active.created[i],path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(args.length,0,path);
      const size = self.length, width = active.ctor.BYTES_PER_ELEMENT;
      const raw = allBytes();
      if (views) {
        assert.equal(active.compared,2*i,path);
        assert.equal(active.created.length,2,path);
        assert.deepEqual(Array.from(active.created[1]),expectedRows[i],path);
        active.after = expectedRows[i].slice(0,size).reverse().concat(expectedRows[i].slice(size));
      } else {
        assert.deepEqual(raw,zero,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.length,size,path);
      const stop = width*size;
      assert.deepEqual(allBytes().slice(stop),raw.slice(stop),path);
      if (views) {
        assert.deepEqual(Array.from(active.created[1]),active.after,path);
        assert.deepEqual(Array.from(active.created[0]),active.after.slice(0,4),path);
      } else assert.deepEqual(allBytes(),zero,path);
      return result;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.ok(buffer,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,created:[],reversed:0,compared:0};
          const result = Reflect.apply(body,that,[constructor(row.ctor),pair[1]]);
          assert.equal(active.created.length,2,path);
          assert.equal(active.reversed,2,path);
          assert.equal(active.compared,views ? 4 : 0,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,visits,used.size],[1,roster.length,2*roster.length],path);
  };
}
