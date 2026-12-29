import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/set/BigInt/array-arg-src-tonumber-value-type-conversions.js",{big:true}],
  ["test/built-ins/TypedArray/prototype/set/array-arg-src-tonumber-value-type-conversions.js",{big:false}],
]);

export function typedSetCoerceProfile(path) {
  if (cases.has(path)) return "typedSetCoerce";
}

export function typedSetCoerceMetadata(row,profile) {
  assert.ok(profile === "typedSetCoerce" && cases.has(row.path),row.path);
  const features = cases.get(row.path).big ? ["BigInt","TypedArray"] : ["TypedArray"];
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],
    row.path);
}

export function typedSetCoercePlan(row,source,harness,profile) {
  typedSetCoerceMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,cases.get(row.path));
}

function observe(ctx,path,{big}) {
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const cells = big ? [0n,1n,42n,0n,1n] : [1,0,0,1,0,42,42,0,1];
  const empty = cells.map(() => big ? 0n : 0);
  const seed = big ? 42n : 42;
  const inputs = big ? [false,true] : ["1","",false,true,null];
  const fresh = new WeakSet();
  let visits = 0, helpers = 0, s;

  function monitor(arr,undo,events) {
    assert.equal(Object.getPrototypeOf(arr),ctx.Array.prototype,path);
    assert.equal(arr.length,cells.length,path);
    assert.deepEqual(Array.from(arr).slice(0,inputs.length),inputs,path);
    const first = inputs.length;
    const second = big ? -1 : first + 1;
    const expected = [];
    for (let i = 0; i < arr.length; ++i) {
      const d = Object.getOwnPropertyDescriptor(arr,i);
      const x = d.value;
      expected.push([i,"get"]);
      Object.defineProperty(arr,i,{configurable:true,enumerable:true,get() {
        assert.equal(this,arr,path);
        assert.deepEqual(Array.from(s.target),cells.slice(0,i).concat(empty.slice(i)),path);
        events.push([i,"get"]);
        return x;
      }});
      undo.push(() => Object.defineProperty(arr,i,d));
      if (i < inputs.length) continue;
      const array = i > first && i !== second;
      assert.equal(Object.getPrototypeOf(x),array ? ctx.Array.prototype : ctx.Object.prototype,path);
      if (array) assert.deepEqual(Array.from(x),i === cells.length - 1 ? [1] : [],path);
      else assert.deepEqual(Reflect.ownKeys(x),i === first ? ["valueOf"] : ["toString"],path);
      for (const name of ["valueOf","toString"]) {
        const old = Object.getOwnPropertyDescriptor(x,name);
        if (name === "valueOf" || i !== first) expected.push([i,name]);
        if (i !== first && name === "valueOf") assert.equal(x[name],ctx.Object.prototype.valueOf,path);
        if (array && name === "toString") assert.equal(x[name],ctx.Array.prototype.toString,path);
        const hook = new Proxy(x[name],{
          apply(fn,self,args) {
            assert.equal(self,x,path);
            assert.equal(args.length,0,path);
            events.push([i,name]);
            const result = Reflect.apply(fn,self,args);
            const wanted = name === "valueOf" ? (i === first ? seed : x) :
              i === second ? "42" : i === cells.length - 1 ? "1" : "";
            assert.equal(result,wanted,path);
            return result;
          }
        });
        Object.defineProperty(x,name,{value:hook,configurable:true,writable:true});
        undo.push(() => old ? Object.defineProperty(x,name,old) : Reflect.deleteProperty(x,name));
      }
    }
    return expected;
  }

  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(s.phase,"call",path);
      assert.equal(self,s.target,path);
      assert.equal(args.length,1,path);
      const undo = [], events = [];
      try {
        const expected = monitor(args[0],undo,events);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.deepEqual(events,expected,path);
        assert.deepEqual(Array.from(self),cells,path);
        s.phase = "compare";
        return result;
      } finally {
        for (const restore of undo.reverse()) restore();
      }
    }
  });
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.target,path);
      assert.equal(args[1],s.expected,path);
      assert.deepEqual(Array.from(args[1]),cells,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      s.phase = "assert";
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.equal(s.phase,"assert",path);
      assert.deepEqual(Array.from(args),[true,`sample: [${cells}], expected: [${cells}]`],path);
      const result = Reflect.apply(fn,self,args);
      s.phase = "done";
      return result;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++helpers,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          const C = row.ctor;
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,row.name,path);
          s = {phase:"direct"};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(s.phase,"factory",path);
              assert.equal(values.length,1,path);
              assert.deepEqual(Array.from(values[0]),cells,path);
              s.input = Reflect.apply(factory,receiver,values);
              s.phase = "construct";
              return s.input;
            }
          });
          const ctor = new Proxy(C,{
            construct(target,values) {
              const direct = s.phase === "direct";
              if (!direct) assert.equal(s.phase,"construct",path);
              assert.equal(values.length,1,path);
              assert.equal(values[0],direct ? cells.length : s.input,path);
              const view = Reflect.construct(target,values,target);
              assert.ok(!fresh.has(view),path);
              fresh.add(view);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              assert.deepEqual(Array.from(view),direct ? empty : cells,path);
              if (direct) {
                s.target = view;
                s.phase = "factory";
              } else {
                s.expected = view;
                assert.notEqual(view.buffer,s.target.buffer,path);
                s.phase = "call";
              }
              return view;
            }
          });
          const out = Reflect.apply(body,that,[ctor,make]);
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
    assert.deepEqual([helpers,visits],[1,roster.length],path);
  };
}
