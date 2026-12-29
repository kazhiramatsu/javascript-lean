import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(toSorted|toReversed|with)\/([a-z-]+)\.js$/;
const scripts = new Map([
  ["toReversed/reverses",[
    [[],[]],[[1],[1]],[[1,2,3,4],[4,3,2,1]],
  ]],
  ["toSorted/comparefn-default",[
    [[4,2,1,3],[1,2,3,4]],[[111,33,22,11,3,2,1],[1,2,3,11,22,33,111]],
  ]],
  ["toSorted/comparefn-controls-sort",[
    [[1,2,3,4],[4,3,2,1]],[[4,3,2,1],[4,3,2,1]],
    [[33,3,22,2,111,11,1],[111,33,22,11,3,2,1]],
  ]],
]);

function script(path) {
  const parts = directory.exec(path);
  if (!parts) return;
  const [,method,name] = parts;
  if (name === "ignores-species") return {profile:"typedChangeKind",method};
  const rows = scripts.get(method+"/"+name);
  if (rows) return {profile:"typedChange",method,descending:name==="comparefn-controls-sort",rows};
}

export function typedChangeProfile(path) {
  return script(path)?.profile;
}

export function typedChangeMetadata(row,profile) {
  assert.ok(profile && profile === typedChangeProfile(row.path),row.path);
  const kind = profile === "typedChangeKind";
  const includes = kind ? ["testTypedArray.js"] : ["testTypedArray.js","compareArray.js"];
  const features = [...(kind?["Symbol.species"]:[]),"TypedArray","change-array-by-copy"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,
      includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedChangePlan(row,source,harness,profile) {
  typedChangeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  if (profile === "typedChangeKind") return ctx => observeKind(ctx,row.path,spec.method);
  return ctx => observe(ctx,row.path,spec);
}

// Second realm only. Intrinsic getters bypass any own length or constructor.
function matrix(ctx,path) {
  const proto = ctx.TypedArray.prototype;
  const length = Object.getOwnPropertyDescriptor(proto,"length").get;
  const buffer = Object.getOwnPropertyDescriptor(proto,"buffer").get;
  const byteOffset = Object.getOwnPropertyDescriptor(proto,"byteOffset").get;
  const used = new Set();
  function image(obj,C,items) {
    assert.equal(Object.getPrototypeOf(obj),C.prototype,path);
    assert.equal(Reflect.apply(length,obj,[]),items.length,path);
    assert.deepEqual(Array.from(obj),items,path);
  }
  function input(obj,C,items) {
    image(obj,C,items);
    assert.ok(!used.has(obj),path);
    used.add(obj);
    used.add(Reflect.apply(buffer,obj,[]));
  }
  function output(obj,C,items) {
    image(obj,C,items);
    assert.equal(Reflect.apply(byteOffset,obj,[]),0,path);
    const block = Reflect.apply(buffer,obj,[]);
    assert.ok(!used.has(obj) && !used.has(block),path);
    assert.equal(Object.getPrototypeOf(block),ctx.ArrayBuffer.prototype,path);
    assert.equal(block.byteLength,C.BYTES_PER_ELEMENT*items.length,path);
    if ("resizable" in block) assert.equal(block.resizable,false,path);
    used.add(obj);
    used.add(block);
  }
  return {image,input,output};
}

function observe(ctx,path,{method,descending,rows}) {
  const roster = factoryRoster(ctx,false);
  const {image,input,output} = matrix(ctx,path);
  let calls = 0, cursor = 0, active;
  const proto = ctx.TypedArray.prototype;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const {ctor} = active;
      const [before,after] = rows[active.called++];
      assert.equal(active.pending,undefined,path);
      input(self,ctor,before);
      assert.equal(args.length,descending ? 1 : 0,path);
      let comparisons = 0;
      if (descending) {
        assert.equal(args[0],ctx.reverseNumericCompare,path);
        args[0] = new Proxy(args[0],{
          apply(compare,that,pair) {
            comparisons++;
            assert.equal(that,undefined,path);
            assert.equal(pair.length,2,path);
            assert.ok(pair.every(item => before.includes(item)),path);
            const result = Reflect.apply(compare,that,pair);
            assert.equal(result,pair[1]-pair[0],path);
            return result;
          }
        });
      }
      const result = Reflect.apply(fn,self,args);
      image(self,ctor,before);
      output(result,ctor,after);
      if (!descending) assert.equal(comparisons,0,path);
      active.pending = result;
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const [,after] = rows[active.called-1];
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.pending,path);
      assert.ok(ctx.Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),after,path);
      active.pending = undefined;
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {called:0,ctor:row.ctor};
          const result = Reflect.apply(body,that,pair);
          assert.equal(active.called,rows.length,path);
          assert.equal(active.pending,undefined,path);
          active = undefined;
          return result;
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

// Check both visible constructor shadows and the poison getter. Calling
// the getter still throws the original error in the observed realm.
function observeKind(ctx,path,method) {
  const roster = factoryRoster(ctx,false);
  const {image,input,output} = matrix(ctx,path);
  const before = method === "with" ? [1,2,3] : [];
  const after = method === "with" ? [2,2,3] : [];
  const proto = ctx.TypedArray.prototype;
  let calls = 0, cursor = 0, poisonReads = 0, active;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      if (active && args[1] === "constructor") {
        const [obj,,descriptor] = args;
        assert.equal(active.called,2,path);
        assert.equal(active.poison,undefined,path);
        assert.deepEqual(Reflect.ownKeys(descriptor),["get"],path);
        active.poison = obj;
        active.getter = descriptor.get = new Proxy(descriptor.get,{
          apply(getter,receiver,values) {
            poisonReads++;
            return Reflect.apply(getter,receiver,values);
          }
        });
      }
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      if (active?.answer) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],active.answer,path);
        assert.equal(result,active.ctor.prototype,path);
        active.answer = undefined;
        active.probes++;
      }
      return result;
    }
  });
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const {ctor:C} = active;
      const other = C === ctx.Uint8Array ? ctx.Int32Array : ctx.Uint8Array;
      const i = active.called++;
      assert.equal(active.made,i+1,path);
      assert.equal(active.answer,undefined,path);
      assert.deepEqual(Array.from(args),method === "with" ? [0,2] : [],path);
      input(self,C,before);
      const d = Object.getOwnPropertyDescriptor(self,"constructor");
      if (i < 2) {
        assert.equal(d.writable && d.enumerable && d.configurable,true,path);
        if (i === 0) assert.equal(d.value,other,path);
        else {
          assert.deepEqual(Reflect.ownKeys(d.value),[ctx.Symbol.species],path);
          assert.equal(d.value[ctx.Symbol.species],other,path);
        }
      } else {
        assert.equal(i,2,path);
        assert.equal(active.poison,self,path);
        assert.equal(d.get,active.getter,path);
        assert.deepEqual([d.set,d.enumerable,d.configurable],[undefined,false,false],path);
      }
      const result = Reflect.apply(fn,self,args);
      image(self,C,before);
      output(result,C,after);
      if (i < 2) active.answer = result;
      assert.equal(poisonReads,0,path);
      return result;
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {made:0,called:0,probes:0,ctor:row.ctor};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.equal(input.length,1,path);
              if (before.length) {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),before,path);
              } else assert.equal(input[0],0,path);
              assert.equal(active.made++,active.called,path);
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.deepEqual([active.made,active.called,active.probes],[3,3,2],path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor,poisonReads],[1,roster.length,0],path);
  };
}
