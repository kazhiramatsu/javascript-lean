import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(reverse|sort)\/(BigInt\/)?(get-length-uses-internal-arraylength|arraylength-internal)\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (!hit) return;
  const method = hit[1], sort = method === "sort";
  if (sort !== (hit[3] === "arraylength-internal")) return;
  return {big:!!hit[2],method,sort,profile:sort ? "typedSortLength" : "typedReverseLength"};
}

export function typedInPlaceLengthProfile(path) {
  return script(path)?.profile;
}

export function typedInPlaceLengthMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const features = [...(spec.big ? ["BigInt"] : []),"TypedArray"];
  const includes = ["testTypedArray.js",...(spec.sort ? ["compareArray.js"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedInPlaceLengthPlan(row,source,harness,profile) {
  typedInPlaceLengthMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec);
}

function observe(ctx,path,{big,method,sort}) {
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,true);
  const proto = ctx.TypedArray.prototype;
  const count = Object.getOwnPropertyDescriptor(proto,"length").get;
  const cells = (sort ? [42,42,42] : [42,43]).map(big ? BigInt : Number);
  const after = sort ? cells : cells.slice().reverse();
  const snap = obj => cells.map((_,i) => obj[i]);
  let active, shared = 0, visits = 0, ran = 0, observed;

  // The script reuses one descriptor. The relay retains that getter identity
  // at all three sites and makes the late helper reads distinguishable.
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [owner,key,desc] = args;
      assert.equal(args.length,3,path);
      assert.equal(key,"length",path);
      assert.equal(desc,ctx.desc,path);
      assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
      assert.equal(ctx.getCalls,0,path);
      if (!active) {
        assert.equal(shared++,0,path);
        assert.equal(owner,proto,path);
        assert.equal(desc.get.name,"getLen",path);
        observed = new Proxy(desc.get,{
          apply(getter,receiver,input) {
            assert.equal(active.phase,"comparing",path);
            assert.equal(input.length,0,path);
            assert.equal(receiver,active.view,path);
            assert.equal(ctx.getCalls,active.getters++,path);
            const result = Reflect.apply(getter,receiver,input);
            assert.equal(result,0,path);
            assert.equal(ctx.getCalls,active.getters,path);
            return result;
          }
        });
        desc.get = observed;
      } else {
        assert.equal(active.phase,"ready",path);
        assert.equal(owner,active.defines++ === 0 ? active.C.prototype : active.view,path);
      }
      assert.equal(desc.get,observed,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,owner,path);
      const actual = Object.getOwnPropertyDescriptor(owner,key);
      assert.equal(actual.get,observed,path);
      assert.equal(actual.set,undefined,path);
      assert.equal(actual.configurable,owner === proto,path);
      assert.equal(actual.enumerable,false,path);
      return result;
    }
  });

  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(active.phase,"ready",path);
      assert.equal(active.defines,2,path);
      assert.equal(self,active.view,path);
      assert.equal(args.length,0,path);
      assert.equal(ctx.getCalls,0,path);
      const buffer = self.buffer;
      assert.deepEqual(snap(self),cells,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(result.buffer,buffer,path);
      assert.equal(Reflect.apply(count,self,[]),cells.length,path);
      assert.deepEqual(snap(self),after,path);
      assert.equal(ctx.getCalls,0,path);
      active.phase = "returned";
      return result;
    }
  });

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.phase,"returned",path);
      assert.equal(args[0],0,path);
      assert.equal(args[1],0,path);
      assert.equal(ctx.getCalls,0,path);
      const result = Reflect.apply(fn,self,args);
      active.phase = "counted";
      return result;
    }
  });
  if (sort) {
    ctx.compareArray = new Proxy(ctx.compareArray,{
      apply(fn,self,args) {
        assert.equal(active.phase,"counted",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],active.view,path);
        assert.equal(args[1],active.view,path);
        active.phase = "comparing";
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        assert.equal(active.getters,3,path);
        assert.equal(ctx.getCalls,3,path);
        active.phase = "compared";
        return result;
      }
    });
  }

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(ran++,0,path);
      assert.equal(shared,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {C:row.ctor,phase:"start",getters:0,defines:0};
          const ctor = new Proxy(pair[0],{
            construct(C,input,newTarget) {
              assert.equal(newTarget,ctor,path);
              assert.equal(active.phase,"factory",path);
              assert.equal(input.length,1,path);
              assert.equal(input[0],active.seed,path);
              const view = Reflect.construct(C,input,C);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              assert.equal(Reflect.apply(count,view,[]),cells.length,path);
              active.phase = "ready";
              active.view = view;
              return view;
            }
          });
          const factory = new Proxy(pair[1],{
            apply(make,that,input) {
              assert.equal(active.phase,"start",path);
              assert.equal(input.length,1,path);
              assert.ok(Array.isArray(input[0]),path);
              assert.deepEqual(Array.from(input[0]),cells,path);
              active.seed = Reflect.apply(make,that,input);
              assert.equal(active.seed,input[0],path);
              active.phase = "factory";
              return active.seed;
            }
          });
          const result = Reflect.apply(body,receiver,[ctor,factory]);
          assert.equal(active.phase,sort ? "compared" : "counted",path);
          assert.equal(active.getters,sort ? 3 : 0,path);
          assert.equal(ctx.getCalls,active.getters,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([ran,shared,visits],[1,1,roster.length],path);
  };
}
