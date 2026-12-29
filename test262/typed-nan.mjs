import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["nans.js","cfc08a1415d798879d544b58e11bee1e368f7ca52e1bbf3652c77737050bc90d"],
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const base = "test/built-ins/TypedArray/prototype/";
const copy = ["nans.js","compareArray.js","testTypedArray.js"];
const origin = ["nans.js","testTypedArray.js","compareArray.js"];
const compare = ["nans.js","testTypedArray.js"];
const internals = "test/built-ins/TypedArrayConstructors/internals/";
const consistent = "/conversion-operation-consistent-nan.js";
const plans = new Map([
  [base+"fill/fill-values-conversion-operations-consistent-nan.js",["fill","typedNaNCompare",compare,true]],
  [internals+"DefineOwnProperty"+consistent,["define","typedNaNCompare",compare,true]],
  [internals+"Set"+consistent,["assign","typedNaNCompare",compare,true]],
  [base+"map/return-new-typedarray-conversion-operation-consistent-nan.js",
    ["map","typedNaNOrigin",origin,false]],
  ["test/built-ins/TypedArrayConstructors/ctors/object-arg/conversion-operation-consistent-nan.js",
    ["twice","typedNaNOrigin",origin,false]],
  [base+"slice/bit-precision.js",["slice","typedNaNCopy",copy,false]],
  [base+"copyWithin/bit-precision.js",["copyWithin","typedNaNCopy",copy,true]],
]);

export const typedNaNProfile = path => plans.get(path)?.[1];

export function typedNaNMetadata(row,profile) {
  assert.ok(profile && typedNaNProfile(row.path) === profile,row.path);
  const [kind, , includes] = plans.get(row.path);
  const features = kind === "assign"
    ? ["align-detached-buffer-semantics-with-web-reality","TypedArray"] : ["TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedNaNPlan(row,source,harness,profile) {
  typedNaNMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const [kind, , ,exclude] = plans.get(row.path);
  return ctx => observe(ctx,row.path,kind,exclude);
}

function observe(ctx,path,kind,exclude) {
  const floats = [ctx.Float64Array,ctx.Float32Array,...(ctx.Float16Array ? [ctx.Float16Array] : [])];
  const loops = plans.get(path)[1] === "typedNaNCompare";
  const roster = factoryRoster(ctx,false,false,loops).filter(row => floats.includes(row.ctor));
  assert.deepEqual(Array.from(ctx.floatArrayConstructors),floats,path);
  const inputs = ctx.NaNs;
  function intact() {
    assert.equal(ctx.NaNs,inputs,path);
    assert.equal(inputs.length,9,path);
    assert.ok(Array.from(inputs).every(Number.isNaN),path);
  }
  intact();
  let calls = 0, count = 0, active;
  const monitor = (loops ? repeated : kind === "map" || kind === "twice" ? originBytes : copyBytes)(
    ctx,path,kind,() => active);
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,exclude ? 4 : 2,path);
      assert.equal(args[1],ctx.floatArrayConstructors,path);
      if (exclude) {
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[count++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          intact();
          active = {C:row.ctor};
          const result = monitor(body,receiver,pair);
          assert.equal(active.phase,"done",path);
          intact();
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,count],[1,roster.length],path);
    assert.equal(active,undefined,path);
  };
}

const bytes = view => Array.from(new Uint8Array(view.buffer,view.byteOffset,view.byteLength));

// Check payload identity using raw bytes of the live source. Deliberately
// avoid passing the source's Number values through an encoding oracle.
function copyBytes(ctx,path,kind,state) {
  const proto = ctx.TypedArray.prototype;
  const within = kind === "copyWithin";
  if (within) {
    const each = ctx.Array.prototype.forEach;
    ctx.Array.prototype.forEach = new Proxy(each,{
      apply(fn,self,args) {
        if (self !== ctx.NaNs) return Reflect.apply(fn,self,args);
        const s = state();
        assert.equal(s.phase,"assign",path);
        assert.equal(self,ctx.NaNs,path);
        assert.equal(args.length,1,path);
        let count = 0;
        args[0] = new Proxy(args[0],{
          apply(cb,receiver,inputs) {
            const i = count++;
            assert.equal(inputs.length,3,path);
            assert.ok(Number.isNaN(inputs[0]),path);
            assert.equal(inputs[1],i,path);
            assert.equal(inputs[2],ctx.NaNs,path);
            assert.equal(s.input[i],0,path);
            const result = Reflect.apply(cb,receiver,inputs);
            assert.ok(Number.isNaN(s.input[i]),path);
            return result;
          }
        });
        const result = Reflect.apply(fn,self,args);
        assert.equal(count,9,path);
        s.phase = "call";
        return result;
      }
    });
  }
  proto[kind] = new Proxy(proto[kind],{
    apply(fn,self,args) {
      const s = state();
      assert.equal(s.phase,"call",path);
      assert.equal(self,s.input,path);
      assert.deepEqual(Array.from(args),within ? [9,0] : [],path);
      assert.ok(Array.from(self).slice(0,9).every(Number.isNaN),path);
      s.first = bytes(self).slice(0,s.size);
      if (within) assert.deepEqual(bytes(self).slice(s.size),Array(s.size).fill(0),path);
      const result = Reflect.apply(fn,self,args);
      if (within) {
        assert.equal(result,self,path);
        assert.deepEqual(bytes(result),[...s.first,...s.first],path);
      } else {
        assert.notEqual(self.buffer,result.buffer,path);
        assert.equal(Object.getPrototypeOf(result),s.C.prototype,path);
        assert.deepEqual(bytes(self),s.first,path);
        assert.deepEqual(bytes(result),s.first,path);
      }
      s.output = result;
      s.phase = "compare";
      return result;
    }
  });
  comparisons(ctx,path,within,state);
  return (body,receiver,pair) => {
    const s = state();
    s.phase = within ? "factory" : "new";
    s.size = s.C.BYTES_PER_ELEMENT*9;
    const make = new Proxy(pair[1],{
      apply(fn,self,args) {
        assert.equal(s.phase,"factory",path);
        assert.deepEqual(Array.from(args),[18],path);
        s.argument = Reflect.apply(fn,self,args);
        s.phase = "new";
        return s.argument;
      }
    });
    const wrap = new Proxy(s.C,{
      construct(C,args,newTarget) {
        assert.equal(s.phase,"new",path);
        assert.equal(newTarget,wrap,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],within ? s.argument : ctx.NaNs,path);
        const a = Reflect.construct(C,args,C);
        assert.equal(Object.getPrototypeOf(a),C.prototype,path);
        assert.equal(a.length,within ? 18 : 9,path);
        assert.equal(a.byteOffset,0,path);
        assert.equal(a.buffer.byteLength,a.byteLength,path);
        if (within) assert.deepEqual(bytes(a),Array(s.size*2).fill(0),path);
        s.input = a;
        s.phase = within ? "assign" : "call";
        return a;
      }
    });
    return Reflect.apply(body,receiver,[wrap,make]);
  };
}

function comparisons(ctx,path,within,state) {
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      const s = state();
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.notEqual(args[0],args[1],path);
      for (const [i,ref] of [s.input,s.output].entries()) {
        const view = args[i];
        assert.equal(Object.getPrototypeOf(view),ctx.Uint8Array.prototype,path);
        assert.equal(view.buffer,ref.buffer,path);
        assert.equal(view.byteOffset,i && within ? s.size : 0,path);
        assert.equal(view.length,s.size,path);
        assert.deepEqual(Array.from(view),s.first,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      s.phase = "assert";
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      const s = state();
      assert.equal(s.phase,"assert",path);
      assert.deepEqual(Array.from(args),[true],path);
      const result = Reflect.apply(fn,self,args);
      s.phase = "done";
      return result;
    }
  });
}

// Both constructors and the map callback read the original helper
// array. Never compare a callback's Number bits to a reconstructed NaN.
function originBytes(ctx,path,kind,state) {
  const proto = ctx.TypedArray.prototype;
  const mapping = kind === "map";
  comparisons(ctx,path,false,state);
  function output(s,view) {
    assert.equal(s.phase,"result",path);
    assert.equal(Object.getPrototypeOf(view),s.C.prototype,path);
    assert.equal(view.length,9,path);
    assert.equal(view.byteOffset,0,path);
    assert.notEqual(view.buffer,s.input.buffer,path);
    assert.ok(Array.from(view).every(Number.isNaN),path);
    assert.deepEqual(bytes(s.input),s.first,path);
    assert.deepEqual(bytes(view),s.first,path);
    s.output = view;
    s.phase = "compare";
  }
  if (mapping) {
    proto.map = new Proxy(proto.map,{
      apply(fn,self,args) {
        const s = state();
        assert.equal(s.phase,"map",path);
        assert.equal(self,s.input,path);
        assert.equal(args.length,1,path);
        let k = 0;
        args[0] = new Proxy(args[0],{
          apply(cb,receiver,inputs) {
            assert.equal(receiver,undefined,path);
            assert.equal(inputs.length,3,path);
            assert.ok(Number.isNaN(inputs[0]),path);
            assert.equal(inputs[1],k++,path);
            assert.equal(inputs[2],s.input,path);
            const v = Reflect.apply(cb,receiver,inputs);
            assert.ok(Number.isNaN(v),path);
            return v;
          }
        });
        const result = Reflect.apply(fn,self,args);
        assert.equal(k,9,path);
        s.phase = "result";
        output(s,result);
        return result;
      }
    });
  }
  return (body,receiver,pair) => {
    const s = state();
    s.size = 9*s.C.BYTES_PER_ELEMENT;
    s.phase = "source";
    const wrapper = new Proxy(s.C,{
      construct(C,args,newTarget) {
        assert.equal(newTarget,wrapper,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],ctx.NaNs,path);
        const view = Reflect.construct(C,args,C);
        if (s.phase === "source") {
          assert.equal(Object.getPrototypeOf(view),s.C.prototype,path);
          assert.equal(view.length,9,path);
          assert.equal(view.byteOffset,0,path);
          assert.ok(Array.from(view).every(Number.isNaN),path);
          s.input = view;
          s.first = bytes(view);
          s.phase = mapping ? "map" : "result";
        } else {
          assert.ok(!mapping,path);
          output(s,view);
        }
        return view;
      }
    });
    const unused = new Proxy(pair[1],{apply() { assert.fail("unexpected factory invocation"); }});
    return Reflect.apply(body,receiver,[wrapper,unused]);
  };
}

// Indexed assignment must keep the actual typed array as receiver. The
// precise post-state is checked at the two assertions without putting a
// Proxy between the store and the integer-indexed exotic.
function repeated(ctx,path,kind,state) {
  const fill = kind === "fill", assign = kind === "assign";
  const width = fill ? 3 : 1;
  const F32 = ctx.Float32Array;
  function triple(xs) {
    assert.ok(Array.isArray(xs),path);
    assert.equal(xs.length,3,path);
    assert.ok(Array.from(xs).every(Number.isNaN),path);
  }
  ctx.floatTypedArrayConstructorPrecision = new Proxy(ctx.floatTypedArrayConstructorPrecision,{
    apply(fn,self,args) {
      const s = state();
      assert.equal(s.phase,"precision",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.wrapper,path);
      s.label = Reflect.apply(fn,self,[s.C]);
      assert.equal(s.label,s.C === F32 ? "single" : s.C === ctx.Float64Array ? "double" : "half",path);
      s.phase = "size";
      return s.label;
    }
  });
  function capture(s,view) {
    assert.equal(s.phase,"control",path);
    assert.equal(Object.getPrototypeOf(view),(fill ? F32 : s.C).prototype,path);
    assert.equal(view.length,3,path);
    assert.equal(view.byteOffset,0,path);
    assert.ok(Array.from(view).every(Number.isNaN),path);
    assert.ok(!s.used.has(view.buffer),path);
    s.used.add(view.buffer);
    s.control = view;
    s.keep = bytes(view);
    s.phase = assign ? "assert" : "write";
    return view;
  }
  if (!assign) {
    const owner = fill ? ctx.TypedArray.prototype : ctx.Object;
    const name = fill ? "fill" : "defineProperty";
    owner[name] = new Proxy(owner[name],{
      apply(fn,self,args) {
        const s = state();
        assert.equal(s.phase,"write",path);
        if (fill) {
          assert.equal(self,s.input,path);
          assert.equal(args.length,1,path);
          assert.ok(Number.isNaN(args[0]),path);
        } else {
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,3,path);
          assert.equal(args[0],s.input,path);
          assert.equal(args[1],"0",path);
          assert.deepEqual(Reflect.ownKeys(args[2]),["value"],path);
          assert.ok(Number.isNaN(args[2].value),path);
        }
        const v = Reflect.apply(fn,self,args);
        assert.equal(v,s.input,path);
        assert.ok(Array.from(v).every(Number.isNaN),path);
        s.phase = "assert";
        return v;
      }
    });
  }
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      const s = state();
      assert.equal(s.phase,"assert",path);
      assert.equal(s.input.length,width,path);
      assert.equal(s.control.length,3,path);
      assert.deepEqual(bytes(s.control),s.keep,path);
      const key = s.check % 2 === 0 ? "samples" : "controls";
      const view = key === "samples" ? s.input : s.control;
      const index = Math.floor(s.check / 2);
      assert.ok(Number.isNaN(view[index]),path);
      const text = assign
        ? "The result of `("+key+"[i] !== "+key+"[i])` is true ("+s.label+" precision)"
        : key+" (index="+s.row+") produces a valid NaN ("+s.label+" precision)";
      assert.deepEqual(Array.from(args),[true,text],path);
      const result = Reflect.apply(fn,self,args);
      if (++s.check === 2*width) {
        s.check = 0;
        s.phase = ++s.row === 9 ? "done" : (fill ? "control" : "values");
      }
      return result;
    }
  });
  return (body,receiver,pair) => {
    const s = state();
    Object.assign(s,{row:0,check:0,phase:"precision"});
    const make = new Proxy(pair[1],{
      apply(fn,self,args) {
        assert.equal(args.length,1,path);
        if (s.phase === "size") {
          assert.equal(args[0],width,path);
          s.phase = "input";
        } else {
          assert.equal(s.phase,"values",path);
          triple(args[0]);
          s.phase = "control";
        }
        s.argument = Reflect.apply(fn,self,args);
        return s.argument;
      }
    });
    s.wrapper = new Proxy(s.C,{
      construct(C,args,newTarget) {
        assert.equal(newTarget,s.wrapper,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],s.argument,path);
        const view = Reflect.construct(C,args,C);
        if (s.phase !== "input") {
          assert.ok(!fill,path);
          return capture(s,view);
        }
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.equal(view.byteOffset,0,path);
        assert.deepEqual(Array.from(view),Array(width).fill(0),path);
        s.input = view;
        s.used = new Set([view.buffer]);
        s.phase = fill ? "control" : "values";
        if (fill) {
          // Install only after precision selection on the real constructor.
          const control = new Proxy(F32,{
            construct(fn,xs,nt) {
              assert.equal(nt,control,path);
              assert.equal(xs.length,1,path);
              triple(xs[0]);
              return capture(s,Reflect.construct(fn,xs,fn));
            }
          });
          ctx.Float32Array = control;
        }
        return view;
      }
    });
    try {
      return Reflect.apply(body,receiver,[s.wrapper,make]);
    } finally {
      if (fill) ctx.Float32Array = F32;
    }
  };
}
