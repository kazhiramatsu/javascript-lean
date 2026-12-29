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
  if (name === "immutable") return {profile:"typedChangePreserves",method};
  if (name === "length-property-ignored") return {profile:"typedChangeLength",method};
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
  if (profile === "typedChangePreserves") return ctx => observePreserves(ctx,row.path,spec.method);
  if (profile === "typedChangeLength") return ctx => observeLength(ctx,row.path,spec.method);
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

function observeLength(ctx,path,method) {
  const schedules = [factoryRoster(ctx,false),factoryRoster(ctx,false,true)];
  const {image,input,output} = matrix(ctx,path);
  const proto = ctx.TypedArray.prototype;
  const before = method === "toReversed" ? [0,1,2] : [3,1,2];
  const after = method === "toReversed" ? [2,1,0] : method === "toSorted" ? [1,2,3] : [0,1,2];
  const lengths = [2,3,5,3];
  let visits = 0, active;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      if (!active || args[1] !== "length") return Reflect.apply(fn,self,args);
      const [obj,,d] = args;
      const i = active.changes++;
      if (!active.second) {
        assert.equal(i,active.called,path);
        assert.equal(active.made,i+1,path);
        assert.deepEqual(Reflect.ownKeys(d),["value"],path);
        assert.equal(d.value,lengths[2*i],path);
        active.own = obj;
      } else {
        assert.equal(obj,proto,path);
        assert.equal(i,active.called + active.checked,path);
        assert.deepEqual(Reflect.ownKeys(d),["get"],path);
        assert.equal(Reflect.apply(d.get,{},[]),lengths[i],path);
        d.get = new Proxy(d.get,{
          apply(getter,receiver,input) {
            assert.ok(active?.checking,path);
            assert.equal(receiver,active.result,path);
            assert.equal(input.length,0,path);
            ++active.reads;
            const value = Reflect.apply(getter,receiver,input);
            assert.equal(value,3,path);
            return value;
          }
        });
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,obj,path);
      const set = Object.getOwnPropertyDescriptor(obj,"length");
      if (active.second) {
        assert.equal(set.get,d.get,path);
        assert.deepEqual([set.set,set.enumerable,set.configurable],[undefined,false,true],path);
      } else {
        assert.deepEqual([set.value,set.writable,set.enumerable,set.configurable],
          [lengths[2*i],false,false,false],path);
      }
      return result;
    }
  });
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const i = active.called++;
      assert.equal(active.checked,i,path);
      assert.deepEqual(Array.from(args),method === "with" ? [0,0] : [],path);
      if (!active.second) assert.equal(self,active.own,path);
      assert.equal(active.changes,active.second ? 2*i+1 : i+1,path);
      if (active.second && i === 1) {
        assert.equal(self,active.prior,path);
        image(self,active.ctor,before);
      } else input(self,active.ctor,before);
      active.prior = self;
      const result = Reflect.apply(fn,self,args);
      image(self,active.ctor,before);
      output(result,active.ctor,after);
      active.result = result;
      return result;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const i = active.checked++;
      assert.equal(i+1,active.called,path);
      assert.equal(active.changes,active.second ? 2*i+2 : i+1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.result,path);
      assert.deepEqual(Array.from(args[1]),after,path);
      active.reads = 0;
      active.checking = true;
      const result = Reflect.apply(fn,self,args);
      active.checking = false;
      // One length equality, then four loop tests for the three entries.
      assert.equal(active.reads,active.second ? 5 : 0,path);
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.second,false,path);
      assert.equal(++active.sizes,active.checked,path);
      assert.deepEqual(Array.from(args),[3,3],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      const roster = schedules[visits++];
      const second = visits === 2;
      let cursor = 0;
      assert.equal(args.length,second ? 3 : 1,path);
      if (second) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {made:0,called:0,checked:0,changes:0,sizes:0,second,ctor:row.ctor};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.equal(input.length,1,path);
              assert.ok(Array.isArray(input[0]),path);
              assert.deepEqual(Array.from(input[0]),before,path);
              assert.equal(active.made++,active.called,path);
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.deepEqual([active.made,active.called,active.checked,active.changes,active.sizes],
            second ? [1,2,2,4,0] : [2,2,2,2,2],path);
          active = undefined;
          return result;
        }
      });
      const result = Reflect.apply(fn,self,args);
      assert.equal(cursor,roster.length,path);
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(visits,2,path);
  };
}

// Receiver identity, original contents, untouched backing bytes and fresh
// results. The first output is deliberately discarded by the Script.
function observePreserves(ctx,path,method) {
  const roster = factoryRoster(ctx,false);
  const {input,image,output} = matrix(ctx,path);
  const before = method === "toReversed" ? [0,1,2] : [3,1,2];
  const argsList = method === "with" ? [[0,2],[0,2],[0,3]] : [[],[]];
  const proto = ctx.TypedArray.prototype;
  const bytes = obj => Array.from(new ctx.Uint8Array(obj.buffer));
  let calls = 0, cursor = 0, active;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const s = active;
      const i = s.count++;
      assert.equal(s.phase,i ? "probed" : "created",path);
      assert.ok(i < argsList.length,path);
      assert.deepEqual(Array.from(args),argsList[i],path);
      if (i === 0) {
        s.source = self;
        input(self,s.ctor,before);
        s.buffer = self.buffer;
        s.bytes = bytes(self);
      }
      assert.equal(self,s.source,path);
      image(self,s.ctor,before);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.buffer,s.buffer,path);
      assert.deepEqual(bytes(self),s.bytes,path);
      image(self,s.ctor,before);
      const expected = method === "toReversed" ? [2,1,0] :
        method === "toSorted" ? [1,2,3] : [argsList[i][1],1,2];
      output(result,s.ctor,expected);
      s.last = result;
      s.phase = i ? "identity" : "contents";
      return result;
    },
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      const s = active;
      assert.equal(s.phase,"contents",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.source,path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),before,path);
      s.phase = "probed";
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(fn,self,args) {
      const s = active;
      assert.equal(s.phase,"identity",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.last,path);
      assert.equal(args[1],s.source,path);
      assert.notEqual(s.last,s.source,path);
      s.phase = "probed";
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(cb,that,pair) {
          assert.equal(pair.length,2,path);
          const {ctor,name} = roster[cursor++];
          assert.equal(pair[0],ctor,path);
          assert.equal(pair[1].name,name,path);
          const s = active = {ctor,count:0,phase:"create"};
          pair[1] = new Proxy(pair[1],{
            apply(create,receiver,values) {
              assert.equal(s.phase,"create",path);
              assert.equal(values.length,1,path);
              assert.deepEqual(Array.from(values[0]),before,path);
              s.phase = "created";
              return Reflect.apply(create,receiver,values);
            },
          });
          const out = Reflect.apply(cb,that,pair);
          assert.equal(out,undefined,path);
          assert.equal(s.phase,"probed",path);
          assert.equal(s.count,argsList.length,path);
          active = undefined;
          return out;
        },
      });
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
    assert.equal(active,undefined,path);
  };
}
