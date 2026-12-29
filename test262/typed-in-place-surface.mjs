import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(reverse|sort)\/(BigInt\/)?(preserves-non-numeric-properties|sortcompare-with-no-tostring)\.js$/;

function script(path) {
  const hit = directory.exec(path);
  if (!hit) return;
  const method = hit[1], sort = method === "sort";
  if (sort !== (hit[3] === "sortcompare-with-no-tostring")) return;
  return {big:!!hit[2],method,sort,profile:sort ? "typedSortPrimitive" : "typedReverseProps"};
}

export function typedInPlaceSurfaceProfile(path) {
  return script(path)?.profile;
}

export function typedInPlaceSurfaceMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const features = [...(spec.big ? ["BigInt"] : []),...(spec.sort ? [] : ["Symbol"]),"TypedArray"];
  const includes = ["testTypedArray.js",...(spec.sort ? ["compareArray.js"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedInPlaceSurfacePlan(row,source,harness,profile) {
  typedInPlaceSurfaceMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec);
}

function observe(ctx,path,{big,method,sort}) {
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,false,true);
  const proto = ctx.TypedArray.prototype;
  const owner = big ? ctx.BigInt.prototype : ctx.Number.prototype;
  const old = Object.getOwnPropertyDescriptor(owner,"toString");
  const before = (sort ? [20,100,3] : [0,0]).map(big ? BigInt : Number);
  const after = (sort ? [3,20,100] : [0,0]).map(big ? BigInt : Number);
  let active, visits = 0, helpers = 0, mark, conversions = 0;
  const views = new Set();

  if (!sort) {
    ctx.Symbol = new Proxy(ctx.Symbol,{
      apply(fn,self,args) {
        assert.equal(helpers,0,path);
        assert.equal(mark,undefined,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],"1",path);
        mark = Reflect.apply(fn,self,args);
        assert.equal(mark.description,"1",path);
        assert.equal(Symbol.keyFor(mark),undefined,path);
        return mark;
      }
    });
  }

  function inspect(obj) {
    assert.equal(ctx.s,mark,path);
    assert.equal(typeof mark,"symbol",path);
    assert.deepEqual(Array.from(Reflect.ownKeys(obj)),["0","1","foo","bar",mark],path);
    for (const [k,value] of [["foo",42],["bar","bar"],[mark,1]]) {
      const d = Object.getOwnPropertyDescriptor(obj,k);
      assert.equal(d.value,value,path);
      assert.ok(d.writable && d.enumerable && d.configurable,path);
    }
  }

  if (sort) {
    ctx.compareArray = new Proxy(ctx.compareArray,{
      apply(fn,self,args) {
        assert.equal(active.assertions,1,path);
        assert.equal(active.checked++,0,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],active.view,path);
        assert.ok(Array.isArray(args[1]),path);
        assert.deepEqual(Array.from(args[1]),after,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        return result;
      }
    });
  }

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.phase,"returned",path);
      const expected = (sort ? [false] : [42,"bar",1])[active.assertions++];
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      return Reflect.apply(fn,self,args);
    }
  });

  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(active.phase,"built",path);
      assert.equal(self,active.view,path);
      assert.equal(args.length,0,path);
      const buffer = self.buffer;
      assert.deepEqual(Array.from(self),before,path);
      if (sort) assert.equal(ctx.toStringCalled,false,path);
      else inspect(self);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(result.buffer,buffer,path);
      assert.deepEqual(Array.from(result),after,path);
      if (sort) assert.equal(ctx.toStringCalled,false,path);
      else inspect(result);
      active.phase = "returned";
      return result;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      if (sort) {
        assert.equal(ctx.toStringCalled,false,path);
        const actual = Object.getOwnPropertyDescriptor(owner,"toString");
        assert.equal(typeof actual.value,"function",path);
        assert.notEqual(actual.value,old.value,path);
        for (const k of ["writable","enumerable","configurable"]) assert.equal(actual[k],old[k],path);
        owner.toString = new Proxy(actual.value,{
          apply(method,self,args) {
            conversions++;
            return Reflect.apply(method,self,args);
          }
        });
      }
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {phase:"start",assertions:0,checked:0};
          const ctor = new Proxy(pair[0],{
            construct(C,input,newTarget) {
              assert.equal(newTarget,ctor,path);
              assert.equal(active.phase,"factory",path);
              assert.equal(input.length,1,path);
              assert.equal(input[0],active.arg,path);
              const obj = Reflect.construct(C,input,C);
              assert.equal(Object.getPrototypeOf(obj),C.prototype,path);
              assert.ok(!views.has(obj),path);
              views.add(obj);
              assert.deepEqual(Array.from(obj),before,path);
              active.view = obj;
              active.phase = "built";
              return obj;
            }
          });
          const factory = new Proxy(pair[1],{
            apply(make,that,input) {
              assert.equal(active.phase,"start",path);
              assert.equal(input.length,1,path);
              if (sort) {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),before,path);
              } else assert.equal(input[0],before.length,path);
              active.arg = Reflect.apply(make,that,input);
              active.phase = "factory";
              return active.arg;
            }
          });
          const result = Reflect.apply(body,receiver,[ctor,factory]);
          assert.equal(active.phase,"returned",path);
          assert.equal(active.assertions,sort ? 1 : 3,path);
          assert.equal(active.checked,sort ? 1 : 0,path);
          if (sort) assert.equal(ctx.toStringCalled,false,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,visits,views.size,conversions],[1,roster.length,roster.length,0],path);
  };
}
