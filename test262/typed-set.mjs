import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const root = /^test\/built-ins\/TypedArray\/prototype\/set\/(BigInt\/)?(.*)\.js$/;
const gates = new Set([
  "array-arg-negative-integer-offset-throws",
  "array-arg-return-abrupt-from-src-get-length",
  "array-arg-return-abrupt-from-src-length-symbol",
  "array-arg-return-abrupt-from-src-length",
  "array-arg-return-abrupt-from-tointeger-offset-symbol",
  "array-arg-return-abrupt-from-tointeger-offset",
  "array-arg-return-abrupt-from-toobject-offset",
  "typedarray-arg-negative-integer-offset-throws",
  "typedarray-arg-return-abrupt-from-tointeger-offset-symbol",
  "typedarray-arg-return-abrupt-from-tointeger-offset",
  "typedarray-arg-src-range-greather-than-target-throws-rangeerror",
]);

const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
const cuts = new Set([
  "array-arg-targetbuffer-detached-on-tointeger-offset-throws",
  "array-arg-targetbuffer-detached-throws",
  "typedarray-arg-srcbuffer-detached-during-tointeger-offset-throws",
  "typedarray-arg-targetbuffer-detached-during-tointeger-offset-throws"
]);

const compareDigest = "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d";
const effects = new Set([
  "array-arg-return-abrupt-from-src-get-value",
  "array-arg-return-abrupt-from-src-tonumber-value-symbol",
  "array-arg-return-abrupt-from-src-tonumber-value",
  "array-arg-set-values-in-order",
  "array-arg-src-values-are-not-cached"
]);

const tables = new Set([
  "typedarray-arg-set-values-diff-buffer-other-type-sab",
  "typedarray-arg-set-values-diff-buffer-other-type",
  "typedarray-arg-set-values-diff-buffer-same-type-sab",
  "typedarray-arg-set-values-diff-buffer-same-type",
  "typedarray-arg-set-values-same-buffer-same-type-sab",
  "typedarray-arg-set-values-same-buffer-same-type"
]);

const slots = new Set([
  "array-arg-target-arraylength-internal",
  "typedarray-arg-src-arraylength-internal",
  "typedarray-arg-src-byteoffset-internal",
  "typedarray-arg-target-arraylength-internal",
  "typedarray-arg-target-byteoffset-internal"
]);

const bigValues = new Set([
  "boolean-tobigint",
  "null-tobigint",
  "number-tobigint",
  "string-nan-tobigint",
  "string-tobigint",
  "symbol-tobigint",
  "undefined-tobigint"
]);

function plan(path) {
  const match = root.exec(path);
  if (!match) return;
  const [,group,name] = match, big = !!group;
  if ((big && (name === "src-typedarray-big" || name === "src-typedarray-not-big-throws"))
      || (!big && name === "src-typedarray-big-throws")) return {path,name,big,profile:"typedSetContent"};
  if (big && bigValues.has(name)) return {path,name,big,profile:"typedSetBigInt"};
  if (big && (name === "bigint-tobigint64" || name === "bigint-tobiguint64")) return {path,name,big,profile:"typedSetWidth"};
  if (name === "array-arg-primitive-toobject") return {path,name,big,profile:"typedSetPrimitive"};
  if (slots.has(name)) return {path,name,big,profile:"typedSetSlots"};
  if (tables.has(name)) return {path,name,big,profile:"typedSetTables",
    shared:name.endsWith("-sab"),alias:name.includes("-same-buffer-"),mixed:name.includes("-other-type")};
  if (!big && name === "bit-precision") return {path,name,big,profile:"typedSetPayload"};
  if (!big && name === "array-arg-targetbuffer-detached-on-get-src-value-no-throw")
    return {path,name,big,profile:"typedSetLate"};
  if (effects.has(name)) return {path,name,big,profile:"typedSetEffects"};
  if (cuts.has(name)) return {path,name,big,profile:"typedSetDetach"};
  if (gates.has(name)) return {path,name,big,profile:"typedSetGate"};
}

export const typedSetProfile = path => plan(path)?.profile;

export function typedSetMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {name,big} = info;
  const features = [...(big || profile === "typedSetContent" ? ["BigInt"] : []),...(info.shared ? ["SharedArrayBuffer"] : []),
    ...(name.endsWith("-symbol") ? ["Symbol"] : []),"TypedArray"];
  if (profile === "typedSetPrimitive" || name === "symbol-tobigint") features.push("Symbol");
  const includes = profile === "typedSetWidth" ? [] : profile === "typedSetPayload" ? ["nans.js","compareArray.js","testTypedArray.js"] : ["testTypedArray.js"];
  if (profile === "typedSetDetach" || profile === "typedSetLate") includes.push("detachArrayBuffer.js");
  if (profile === "typedSetEffects" || profile === "typedSetTables" || profile === "typedSetPrimitive") includes.push("compareArray.js");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

function capture(state,op) {
  try {
    return op();
  } catch (e) {
    state.error ??= e;
    throw e;
  }
}

// Observe the internal ordinary method order while forwarding the
// original receiver, including Object.prototype.valueOf's fallback.
function watch(state,subject) {
  const {path,events} = state;
  const proxy = new Proxy(subject,{
    get(original,key,self) {
      assert.equal(self,proxy,path);
      const name = key === Symbol.toPrimitive ? "@@toPrimitive" : key;
      events.push(name);
      const v = capture(state,() => Reflect.get(original,key,original));
      if (name === "length" && v !== null && typeof v === "object") return watch(state,v);
      if (typeof v !== "function") return v;
      return new Proxy(v,{
        apply(fn,receiver,args) {
          assert.equal(receiver,proxy,path);
          assert.equal(args.length,0,path);
          events.push(name+"()");
          return capture(state,() => Reflect.apply(fn,original,args));
        }
      });
    }
  });
  return proxy;
}

const ranges = [[2,2,1],[1,2,0],[1,0,2],[2,2,Infinity]];
const negative = [-1,-1.00001,-Infinity];
const cast = i => ["@@toPrimitive","valueOf","valueOf()",...(i ? ["toString","toString()"] : [])];
function gate(ctx,info) {
  const {name,big} = info;
  const self = name.startsWith("typedarray-arg-");
  const vals = big ? [1n,2n,3n] : [1,2,3];
  const result = {source:self ? "self" : "list",error:"TypeError",events:[],alloc:[0]};
  if (name.includes("src-range-")) return ranges.map(([dst,src,n]) =>
    ({...result,source:"typed",offset:n,error:"RangeError",alloc:[dst,src]}));
  if (name.includes("negative-integer")) return negative.map(offset =>
    ({...result,offset,values:vals.slice(0,1),alloc:[self ? 0 : 4],error:"RangeError"}));
  if (name.includes("-toobject-")) return [undefined,null].map(value =>
    ({...result,source:"nullish",value,alloc:[vals]}));
  if (name.includes("-tointeger-")) {
    if (name.endsWith("-symbol")) return [{...result,offset:ctx.s,values:vals.slice(0,1),alloc:[self ? 0 : 2]}];
    return [ctx.obj1,ctx.obj2].map((offset,i) =>
      ({...result,values:[],offset,error:"Test262Error",events:cast(i)}));
  }
  const base = {...result,source:"record",alloc:[vals],error:"Test262Error"};
  if (name.endsWith("-length-symbol"))
    return [{...base,error:"TypeError",value:ctx.obj,events:["length"]}];
  if (name.endsWith("-get-length")) return [{...base,value:ctx.obj,events:["length"]}];
  return [ctx.obj1,ctx.obj2].map((value,i) => ({...base,value,events:["length",...cast(i)]}));
}

function gateCall(ctx,state,fn,self,args) {
  const {path,views,attempts} = state;
  const i = state.index++, action = attempts[i];
  const {source,offset,error,events,alloc} = action;
  const pair = source === "typed";
  assert.equal(views.length,pair ? 2*(i+1) : 1,path);
  assert.equal(self,views[pair ? i*2 : 0].view,path);
  assert.equal(args.length,offset === undefined ? 1 : 2,path);
  assert.equal(args[1],offset,path);
  const current = {path,events:[]}, forwarded = args.slice();
  if (source === "list") {
    assert.ok(Array.isArray(args[0]),path);
    assert.deepEqual(Array.from(args[0]),action.values,path);
    forwarded[0] = watch(current,args[0]);
  } else if (source === "self") {
    assert.equal(args[0],self,path);
  } else if (pair) {
    assert.equal(args[0],views[i*2+1].view,path);
    assert.notEqual(args[0].buffer,self.buffer,path);
    assert.equal(args[0].length,alloc[1],path);
  } else {
    assert.equal(args[0],action.value,path);
    if (source === "record") forwarded[0] = watch(current,args[0]);
  }
  if (typeof offset === "object") forwarded[1] = watch(current,offset);
  if (state.info.name.endsWith("offset-symbol")) assert.equal(typeof offset,"symbol",path);
  let thrown;
  try {
    Reflect.apply(fn,self,forwarded);
  } catch (e) {
    thrown = e;
  }
  assert.equal(thrown?.constructor,ctx[error],path);
  if (error === "Test262Error") assert.equal(thrown,current.error,path);
  else assert.equal(current.error,undefined,path);
  assert.deepEqual(current.events,events,path);
  for (const {view,values} of views) assert.deepEqual(Array.from(view),values,path);
  throw thrown;
}

function markedInputs(state,make,expected) {
  const {C,path,info} = state;
  const wrappedMake = new Proxy(make,{
    apply(fn,self,args) {
      assert.equal(state.request,undefined,path);
      assert.equal(args.length,1,path);
      const item = expected[state.views.length];
      assert.notEqual(item,undefined,path);
      const incoming = args[0];
      const values = Array.isArray(item) ? item : Array(item).fill(info.big ? 0n : 0);
      if (Array.isArray(item)) {
        assert.ok(Array.isArray(incoming),path);
        assert.deepEqual(Array.from(incoming),item,path);
      } else assert.equal(incoming,item,path);
      const input = Reflect.apply(fn,self,args);
      state.request = {input,values};
      return input;
    }
  });
  const ctor = new Proxy(C,{
    construct(original,args,newTarget) {
      assert.equal(newTarget,ctor,path);
      if (expected[state.views.length] === empty) {
        assert.equal(state.request,undefined,path);
        assert.equal(args.length,0,path);
        const view = Reflect.construct(original,args,original);
        assert.equal(Object.getPrototypeOf(view),C.prototype,path);
        assert.equal(view.length,0,path);
        state.views.push({view,values:[]});
        return view;
      }
      assert.equal(args.length,1,path);
      const {input,values} = state.request;
      assert.equal(args[0],input,path);
      const view = Reflect.construct(original,args,original);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      assert.deepEqual(Array.from(view),values,path);
      state.views.push({view,values});
      state.request = undefined;
      return view;
    }
  });
  return [ctor,wrappedMake];
}

function observeGate(ctx,info) {
  return visitMutable(ctx,info,{
    set: gateCall,
    inputs(state) {
      const attempts = gate(ctx,info);
      state.attempts = attempts;
      return attempts[0].source === "typed" ? attempts.flatMap(x => x.alloc) : attempts[0].alloc;
    },
    finished(state) { assert.equal(state.index,state.attempts.length,state.path); }
  });
}

// All observed constructors are native. Preserve direct new TA() and
// distinguish it from a wrapped 0 passed to makeCtorArg.
const empty = Symbol("new TA()");

function visitMutable(ctx,info,spec) {
  const {path,big} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,false,true);
  let calls = 0, visits = 0, active;
  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) { return spec.set(ctx,active,fn,self,args); }
  });
  spec.install?.(ctx,() => active);
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,info,C:row.ctor,views:[],events:[],index:0};
          const inputs = spec.inputs(active);
          const result = Reflect.apply(body,receiver,markedInputs(active,pair[1],inputs));
          assert.equal(active.request,undefined,path);
          assert.equal(active.views.length,inputs.length,path);
          spec.finished(active);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([calls,visits],[1,roster.length],path);
    return spec.hostCount?.(visits);
  };
}

const detach = {
  inputs(state) {
    const {name} = state.info;
    state.before = name === "array-arg-targetbuffer-detached-throws";
    state.src = name.includes("-srcbuffer-");
    state.typed = name.startsWith("typedarray-");
    return state.src ? [empty,0] : state.typed ? [2,1] : [2];
  },
  install(ctx,current) {
    ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
      apply(fn,self,args) {
        const state = current();
        const {path,views,src,events,before} = state;
        const {view} = views[src ? 1 : 0];
        assert.equal(args.length,1,path);
        assert.equal(args[0],view.buffer,path);
        assert.equal(args[0].detached,false,path);
        assert.deepEqual(events,before ? [] : ["set",...cast(0)],path);
        events.push("detach");
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.equal(args[0].detached,true,path);
        assert.equal(view.buffer,args[0],path);
        return result;
      }
    });
  },
  set(ctx,state,fn,self,args) {
    const {path,views,before,typed,events,info} = state;
    const i = state.index++;
    assert.equal(self,views[0].view,path);
    assert.equal(self.buffer.detached,before,path);
    assert.equal(args.length,before ? 1 : 2,path);
    const forwarded = [...args];
    events.push("set");
    if (typed) {
      assert.equal(args[0],views[1].view,path);
      assert.notEqual(args[0].buffer,self.buffer,path);
      assert.equal(args[0].buffer.detached,false,path);
    } else {
      if (i === 0) {
        assert.ok(Array.isArray(args[0]),path);
        assert.deepEqual(Array.from(args[0]),[info.big ? 1n : 1],path);
      } else assert.equal(args[0],ctx.obj,path);
      forwarded[0] = watch(state,args[0]);
    }
    if (!before) forwarded[1] = watch(state,args[1]);
    let error;
    try { Reflect.apply(fn,self,forwarded); }
    catch (e) { error = e; }
    assert.equal(error?.constructor,ctx.TypeError,path);
    assert.equal(state.error,undefined,path);
    events.push("type");
    throw error;
  },
  finished(state) {
    const {path,views,src,before,events} = state;
    assert.deepEqual(events,before ? ["detach","set","type","set","type"]
      : ["set",...cast(0),"detach","type"],path);
    for (const [i,{view,values}] of views.entries()) {
      const cut = i === (src ? 1 : 0);
      assert.equal(view.buffer.detached,cut,path);
      if (cut) assert.deepEqual([view.length,view.byteOffset,view.byteLength],[0,0,0],path);
      else assert.deepEqual(Array.from(view),values,path);
    }
  },
  hostCount: n => n,
};

function checkedAt(view,current,path) {
  if (current) {
    assert.equal(view.buffer.detached,false,path);
    assert.deepEqual(Array.from(view),current,path);
  } else {
    assert.equal(view.buffer.detached,true,path);
    assert.deepEqual([view.length,view.byteOffset,view.byteLength],[0,0,0],path);
  }
}

function effectsObserver(info) {
  const {path,big,name,profile} = info;
  const cut = profile === "typedSetLate";
  const order = name.endsWith("-in-order");
  const update = name.endsWith("-not-cached");
  const getter = name.endsWith("-get-value");
  const symbol = name.endsWith("-symbol");
  const coercion = name.endsWith("-tonumber-value");
  const fail = getter || coercion || symbol;
  const target = order || update ? 5 : cut ? [1,2,3] : [1,2,3,4];
  const length = order || cut ? 3 : update ? 5 : 4;
  const convert = v => big ? BigInt(v) : v;
  const start = order ? 1 : 0;
  return {
    inputs(state) {
      state.pending = false;
      state.cuts = 0;
      return [Array.isArray(target) ? target.map(convert) : target];
    },
    install(ctx,current) {
      if (!cut) return;
      ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
        apply(fn,self,args) {
          const state = current();
          assert.equal(state.pending,true,path);
          assert.equal(state.cuts++,0,path);
          const {view} = state.views[0];
          checkedAt(view,[42,2,3],path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],view.buffer,path);
          state.events.push("detach");
          const result = Reflect.apply(fn,self,args);
          checkedAt(view,null,path);
          return result;
        }
      });
    },
    set(ctx,state,fn,self,args) {
      const {views,events} = state;
      const {view,values} = views[0];
      assert.equal(state.index++,0,path);
      assert.equal(view,self,path);
      assert.equal(args.length,order ? 2 : 1,path);
      if (order) assert.equal(args[1],1,path);
      let current = [...values], reads = 0;
      checkedAt(view,current,path);
      const source = new Proxy(args[0],{
        get(original,key,receiver) {
          assert.equal(receiver,source,path);
          checkedAt(view,current,path);
          events.push(key);
          if (key === "length") {
            const n = Reflect.get(original,key,original);
            assert.equal(n,length,path);
            return n;
          }
          const i = reads++;
          assert.equal(key,String(i),path);
          if (update && i === 0)
            for (let j=1; j<5; ++j) assert.equal(original[j],convert(7),path);
          state.pending = cut && i === 1;
          const x = capture(state,() => Reflect.get(original,key,original));
          state.pending = false;
          if (fail && i === 2) {
            if (symbol) {
              assert.equal(typeof x,"symbol",path);
              return x;
            }
            assert.ok(coercion,path);
            assert.equal(typeof x,"object",path);
            return watch(state,x);
          }
          const want = cut && i > 0 ? i === 1 ? undefined : 2 : convert(42+i);
          assert.equal(x,want,path);
          if (cut && i > 0) current = null;
          else {
            if (update && i === 0)
              for (let j=1; j<5; ++j) assert.equal(original[j],convert(42+j),path);
            current[start+i] = x;
          }
          return x;
        }
      });
      let result, thrown;
      try { result = Reflect.apply(fn,self,[source,...args.slice(1)]); }
      catch (e) { thrown = e; }
      checkedAt(view,current,path);
      const sequence = ["length","0","1"];
      if (cut) sequence.push("detach");
      sequence.push("2");
      if (coercion) sequence.push(...cast(0));
      if (update) sequence.push("3","4");
      assert.deepEqual(events,sequence,path);
      if (fail) {
        assert.equal(thrown?.constructor,symbol ? ctx.TypeError : ctx.Test262Error,path);
        if (!symbol) assert.equal(thrown,state.error,path);
        throw thrown;
      }
      if (thrown) throw thrown;
      assert.equal(result,undefined,path);
      return result;
    },
    finished(state) {
      assert.deepEqual([state.index,state.cuts,state.pending],[1,cut ? 1 : 0,false],path);
    },
    hostCount: n => cut ? n : undefined,
  };
}

// Compare actual octets before and after the native copy. The host
// chooses its own NaN encoding and may vary it across initializations.
function observePayload(ctx,info) {
  const {path} = info;
  const floats = [ctx.Float64Array,ctx.Float32Array,...(ctx.Float16Array ? [ctx.Float16Array] : [])];
  const roster = factoryRoster(ctx,false,false,true).filter(row => floats.includes(row.ctor));
  assert.deepEqual(Array.from(ctx.floatArrayConstructors),floats,path);
  assert.equal(ctx.NaNs.length,9,path);
  assert.ok(Array.from(ctx.NaNs).every(Number.isNaN),path);
  const bytes = view => Array.from(new Uint8Array(view.buffer));
  let helpers = 0, visits = 0, active;
  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      const {source,target} = active;
      assert.equal(active.calls++,0,path);
      assert.equal(self,target,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],source,path);
      assert.notEqual(source.buffer,target.buffer,path);
      const before = bytes(source);
      assert.equal(before.length,9*source.BYTES_PER_ELEMENT,path);
      assert.deepEqual(bytes(target),Array(before.length).fill(0),path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.deepEqual(bytes(source),before,path);
      assert.deepEqual(bytes(target),before,path);
      return result;
    }
  });
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(active.comparisons++,0,path);
      assert.equal(active.calls,1,path);
      assert.equal(args.length,2,path);
      for (const [i,view] of [active.source,active.target].entries()) {
        const u = args[i];
        assert.equal(Object.getPrototypeOf(u),ctx.Uint8Array.prototype,path);
        assert.equal(u.buffer,view.buffer,path);
        assert.equal(u.byteOffset,0,path);
        assert.equal(u.length,view.byteLength,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      return result;
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,receiver,args) {
      assert.equal(helpers++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],ctx.floatArrayConstructors,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      const callback = new Proxy(args[0],{
        apply(body,self,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(row.ctor,pair[0],path);
          assert.equal(row.name,pair[1].name,path);
          active = {makes:0,constructions:0,calls:0,comparisons:0};
          const make = new Proxy(pair[1],{
            apply(original,that,inputs) {
              assert.equal(active.makes++,0,path);
              assert.equal(inputs.length,1,path);
              assert.equal(inputs[0],ctx.NaNs,path);
              active.input = Reflect.apply(original,that,inputs);
              return active.input;
            }
          });
          const wrapper = new Proxy(row.ctor,{
            construct(ctor,inputs,newTarget) {
              const first = active.constructions++ === 0;
              assert.equal(newTarget,wrapper,path);
              assert.equal(inputs.length,1,path);
              assert.equal(inputs[0],first ? active.input : ctx.NaNs.length,path);
              const view = Reflect.construct(ctor,inputs,ctor);
              assert.equal(view.length,9,path);
              assert.equal(Object.getPrototypeOf(view),row.ctor.prototype,path);
              if (first) assert.ok(Array.from(view).every(Number.isNaN),path);
              active[first ? "source" : "target"] = view;
              return view;
            }
          });
          const result = Reflect.apply(body,self,[wrapper,make]);
          assert.deepEqual([active.makes,active.constructions,active.calls,active.comparisons],[1,2,1,1],path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,receiver,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,visits],[1,roster.length],path);
    assert.equal(active,undefined,path);
  };
}

function tableRoster(ctx,info) {
  const {path,big,shared,alias} = info;
  if (!shared) return factoryRoster(ctx,big,false,true);
  assert.equal(typeof ctx.SharedArrayBuffer,"function",path);
  if (big) return factoryRoster(ctx,true,alias,true);
  const kinds = [ctx.Int8Array,ctx.Uint8Array,ctx.Int16Array,ctx.Uint16Array,ctx.Int32Array,ctx.Uint32Array];
  const roster = factoryRoster(ctx,false,false,true);
  const names = [...new Set(roster.map(x => x.name))];
  // The shared-prefix numeric source passes no factory filter. Its
  // callback ignores makeCtorArg entirely, including the immutable one.
  if (alias && ctx.makeImmutableArrayBuffer) names.push("bound makeImmutableArrayBuffer");
  return names.flatMap(name => kinds.map(ctor => ({name,ctor})));
}

function tableSchedule(ctx,info,C) {
  const {big,alias,shared,mixed} = info;
  const other = big ? (C === ctx.BigInt64Array ? ctx.BigUint64Array : ctx.BigInt64Array)
    : (C === ctx.Float32Array ? ctx.Float64Array : ctx.Float32Array);
  const first = mixed ? (shared && !big ? ctx.Int32Array : other) : C;
  const later = mixed ? (big ? ctx.BigInt64Array : ctx.Int32Array) : C;
  const offsets = mixed || alias ? [0,1,2] : [1,0,2];
  const dst = big ? [1n,2n,3n,4n] : [1,2,3,4];
  const src = alias ? dst.slice(0,2) : big ? [42n,43n] : [42,43];
  const groups = shared && !alias ? [[true,false,first],[false,true,later],[true,true,later]]
    : [[shared,shared,first]];
  return groups.flatMap(([a,b,ctor],stage) => offsets.map((offset,i) => {
    const make = [];
    if (i === 0 && !mixed && !alias && !a) make.push(src);
    if (!b) make.push(dst);
    const expected = dst.slice();
    expected.splice(offset,2,...src);
    return {a,b,ctor,stage,offset,make,expected,src,dst};
  }));
}

function observeTables(ctx,info) {
  const {path,big,shared,alias} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = tableRoster(ctx,info);
  const observed = new Set();
  const proto = ctx.TypedArray.prototype;
  let active, visits = 0, helpers = 0;
  const bytes = view => Array.from(new Uint8Array(view.buffer));
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      const {C,pending,schedule,sources} = active;
      const row = schedule[active.index++];
      assert.deepEqual(pending.splice(0),row.make,path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],row.offset,path);
      const source = args[0];
      assert.notEqual(self,source,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(Object.getPrototypeOf(source),row.ctor.prototype,path);
      assert.equal(source.buffer === self.buffer,alias,path);
      assert.equal(source.byteOffset,0,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.byteLength,self.buffer.byteLength,path);
      const kind = sab => sab ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
      assert.equal(Object.getPrototypeOf(source.buffer),kind(row.a).prototype,path);
      assert.equal(Object.getPrototypeOf(self.buffer),kind(row.b).prototype,path);
      assert.ok(!observed.has(self.buffer),path);
      observed.add(self.buffer);
      if (!alias) {
        assert.equal(source.byteLength,source.buffer.byteLength,path);
        if (sources[row.stage] === undefined) {
          assert.ok(!observed.has(source.buffer),path);
          observed.add(source.buffer);
          sources[row.stage] = source;
        }
        assert.equal(source,sources[row.stage],path);
      }
      assert.deepEqual(Array.from(source),row.src,path);
      assert.deepEqual(Array.from(self),row.dst,path);
      const oldSource = bytes(source), before = bytes(self);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.deepEqual(Array.from(self),row.expected,path);
      if (!alias) assert.deepEqual(bytes(source),oldSource,path);
      const after = bytes(self), start = row.offset*C.BYTES_PER_ELEMENT;
      const end = start + source.length*C.BYTES_PER_ELEMENT;
      assert.deepEqual(after.slice(0,start),before.slice(0,start),path);
      assert.deepEqual(after.slice(end),before.slice(end),path);
      if (row.ctor === C) assert.deepEqual(after.slice(start,end),oldSource.slice(0,source.byteLength),path);
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      const integerFilter = shared && !big;
      assert.equal(args.length,shared && alias ? big ? 3 : 2 : 4,path);
      if (integerFilter) {
        assert.equal(args[1],ctx.int_views,path);
        assert.deepEqual(Array.from(args[1]),roster.slice(0,6).map(x => x.ctor),path);
      } else assert.equal(args[1],null,path);
      if (shared && alias) {
        if (big) assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      } else {
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          const [C,make] = pair;
          assert.equal(pair.length,2,path);
          assert.equal(C,row.ctor,path);
          assert.equal(make.name,row.name,path);
          active = {C,index:0,pending:[],sources:[],schedule:tableSchedule(ctx,info,C)};
          const wrapped = new Proxy(make,{
            apply(bound,that,inputs) {
              assert.equal(inputs.length,1,path);
              assert.ok(Array.isArray(inputs[0]),path);
              active.pending.push(Array.from(inputs[0]));
              return Reflect.apply(bound,that,inputs);
            }
          });
          // Keep the constructor identity used in the source ternary.
          const result = Reflect.apply(body,receiver,[C,wrapped]);
          assert.equal(active.index,active.schedule.length,path);
          assert.equal(active.pending.length,0,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([helpers,visits],[1,roster.length],path);
  };
}

// Capture the intrinsic accessors before the script shadows them. Do not
// call an accessor installed by the test, even to check the shadow.
function observeSlots(ctx,info) {
  const {path,big,name} = info;
  const byte = name.endsWith("-byteoffset-internal");
  const src = name.includes("-src-");
  const typed = name.startsWith("typedarray-");
  const mutable = big && byte && !src;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,!mutable,mutable);
  const prop = byte ? "byteOffset" : "length";
  const proto = ctx.TypedArray.prototype;
  const length = Object.getOwnPropertyDescriptor(proto,"length").get;
  const offset = Object.getOwnPropertyDescriptor(proto,"byteOffset").get;
  const values = big ? [42n,43n] : [42,43];
  const zero = big ? [0n,0n] : [0,0];
  let active,helpers=0,visits=0,parent=0;
  const shadowed = (subject,configurable=false) => {
    const d = Object.getOwnPropertyDescriptor(subject,prop);
    assert.equal(d.get,ctx.desc.get,path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,configurable,path);
  };
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [o,k,d] = args;
      if (k !== prop || !d || d !== ctx.desc) return Reflect.apply(fn,self,args);
      assert.equal(args.length,3,path);
      if (active) {
        assert.equal(active.calls,0,path);
        if (active.defined.length === 0) assert.equal(o,active.C.prototype,path);
        active.defined.push(o);
      } else {
        assert.equal(parent++,0,path);
        assert.equal(o,proto,path);
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,o,path);
      shadowed(o,o===proto);
      return result;
    }
  });
  function view(v,C) {
    assert.equal(Object.getPrototypeOf(v),C.prototype,path);
    assert.equal(Reflect.apply(length,v,[]),2,path);
    assert.equal(Reflect.apply(offset,v,[]),0,path);
  }
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      const {C,defined,inputs} = active;
      const i = active.calls++;
      if (i === 0) active.receiver=self;
      assert.equal(self,active.receiver,path);
      assert.equal(args.length,1,path);
      assert.equal(ctx.getCalls,0,path);
      assert.equal(defined.length,src && byte ? 4 : 2,path);
      assert.equal(defined[src?i+1:1],src?args[0]:self,path);
      shadowed(proto,true);
      shadowed(C.prototype);
      shadowed(src?args[0]:self);
      view(self,C);
      assert.deepEqual([self[0],self[1]],i?values:zero,path);
      const source=args[0];
      if (typed) {
        const other=big ? (C===ctx.BigInt64Array ? ctx.BigUint64Array : ctx.BigInt64Array)
          : (C===ctx.Uint8Array ? ctx.Int8Array : ctx.Uint8Array);
        view(source,i===0?C:other);
        assert.notEqual(source,self,path);
        assert.equal(source.buffer===self.buffer,i===2,path);
      } else assert.ok(Array.isArray(source),path);
      const incoming=[source[0],source[1]];
      if (i < 2) assert.deepEqual(incoming,values,path);
      assert.deepEqual(inputs,!typed ? [2] : byte && !big ? [2,values,values] : [2,values],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.deepEqual([self[0],self[1]],incoming,path);
      assert.equal(ctx.getCalls,0,path);
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      assert.equal(parent,1,path);
      assert.equal(args[1],null,path);
      assert.equal(args.length,mutable?4:3,path);
      if (mutable) assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args.at(-1)),[mutable?"immutable":"passthrough"],path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          const [C,make] = pair;
          assert.equal(pair.length,2,path);
          assert.equal(C,row.ctor,path);
          assert.equal(make.name,row.name,path);
          active={C,calls:0,defined:[],inputs:[]};
          const wrapped = new Proxy(make,{
            apply(bound,that,inputs) {
              assert.equal(inputs.length,1,path);
              active.inputs.push(Array.isArray(inputs[0]) ? Array.from(inputs[0]) : inputs[0]);
              return Reflect.apply(bound,that,inputs);
            }
          });
          const result = Reflect.apply(body,receiver,[C,wrapped]);
          assert.equal(active.calls,byte?3:1,path);
          assert.equal(ctx.getCalls,0,path);
          active=undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([parent,helpers,visits,ctx.getCalls],[1,1,roster.length,0],path);
  };
}

// This observer does not proxy the source primitive. In particular
// Symbol descriptions and string values are passed through verbatim.
const primitive = {
  inputs(s) {
    s.steps = s.info.big ? [
      [[1n,2n,3n,4n],["567"],[5n,6n,7n,4n],"string"],
      [[1n,2n,3n],[-10,2],[1n,2n,3n],"number"],
      [[1n],[false],[1n],"boolean"],
      [[1n,2n],[null,0],[1n,2n],"symbol"],
      [[1n,2n],[4n,1],[1n,2n],"bigint"]
    ] : [
      [[1,2,3,4,5],["678",1],[1,6,7,8,5],"string"],
      [[1,2,3],[0],[1,2,3],"number"],
      [[1,2,3],[true,2],[1,2,3],"boolean"],
      [[1],[null],[1],"symbol"]
    ];
    return s.steps.map(row => row[0]);
  },
  install(ctx,current) {
    ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
      apply(fn,self,args) {
        const s = current(), {path,index} = s;
        const [, ,expected,label] = s.steps[index];
        assert.equal(s.awaiting,true,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],s.views[index].view,path);
        assert.deepEqual(Array.from(args[0]),expected,path);
        assert.deepEqual(Array.from(args[1]),expected,path);
        assert.equal(args[2],label,path);
        const result = Reflect.apply(fn,self,args);
        s.awaiting=false;
        s.index++;
        return result;
      }
    });
  },
  set(ctx,s,fn,self,args) {
    const {path,index} = s;
    const [before,inputs,expected,label] = s.steps[index];
    assert.ok(!s.awaiting,path);
    assert.equal(s.views.length,index+1,path);
    assert.equal(s.views[index].view,self,path);
    assert.equal(typeof args[0],label,path);
    if (label === "symbol") {
      assert.equal(args[0].description,s.info.big?"desc":undefined,path);
      assert.equal(Symbol.keyFor(args[0]),undefined,path);
      assert.deepEqual(Array.from(args).slice(1),inputs.slice(1),path);
    } else assert.deepEqual(Array.from(args),inputs,path);
    assert.deepEqual(Array.from(self),before,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assert.deepEqual(Array.from(self),expected,path);
    s.awaiting=true;
    return result;
  },
  finished(s) {
    assert.equal(s.awaiting,false,s.path);
    assert.equal(s.index,s.steps.length,s.path);
  }
};

function observeWidth(ctx,info) {
  const {path,name} = info;
  const signed = name === "bigint-tobigint64";
  const C = signed ? ctx.BigInt64Array : ctx.BigUint64Array;
  const proto = Object.getPrototypeOf(C.prototype);
  const mod = 2n**64n, high = mod/2n;
  const inputs = [mod+2n,high+2n,2n,0n,-2n,-high-2n,-mod-2n];
  const result = inputs.map(x => {
    const u = ((x%mod)+mod)%mod;
    return signed && u >= high ? u-mod : u;
  });
  let sets=0,tests=0,receiver;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(sets++,0,path);
      assert.equal(tests,0,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(self,ctx.typedArray,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.vals,path);
      assert.ok(Array.isArray(args[0]),path);
      assert.deepEqual(Array.from(args[0]),inputs,path);
      assert.deepEqual(Array.from(self),Array(inputs.length).fill(0n),path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.deepEqual(Array.from(self),result,path);
      receiver=self;
      return out;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(sets,1,path);
      assert.equal(args[0],result[tests],path);
      assert.equal(args[1],result[tests++],path);
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(receiver,ctx.typedArray,path);
    assert.deepEqual([sets,tests],[1,inputs.length],path);
  };
}

const bigConversion = {
  inputs(s) {
    const {name} = s.info;
    const type = v => ({items:[v],error:"TypeError"});
    const invalid = v => ({items:[v],error:"SyntaxError"});
    const values = (items,result) => ({items,result});
    switch (name) {
      case "boolean-tobigint": s.rounds=[values([false,true],[0n,1n])]; break;
      case "string-tobigint": s.rounds=[values(["","1"],[0n,1n]),
        ...["1n","Infinity","1.1","1e7"].map(invalid)]; break;
      case "string-nan-tobigint": s.rounds=[invalid("definately not a number")]; break;
      case "number-tobigint":
        s.rounds=[type(1),{power:true,error:"TypeError"},...[0,-0,Infinity,-Infinity,NaN].map(type)];
        break;
      case "null-tobigint": s.rounds=[type(null)]; break;
      case "symbol-tobigint": s.rounds=[{symbol:true,error:"TypeError"}]; break;
      case "undefined-tobigint": s.rounds=[type(undefined)]; break;
      default: assert.fail(s.path);
    }
    s.count=s.rounds[0].result?.length??1;
    s.expected=Array(s.count).fill(0n);
    s.checks=0;
    return [s.count];
  },
  install(ctx,current) {
    ctx.Math.pow = new Proxy(ctx.Math.pow,{
      apply(fn,self,args) {
        const s=current();
        assert.ok(s.rounds[s.index].power,s.path);
        assert.deepEqual(Array.from(args),[2,63],s.path);
        assert.equal(s.power,undefined,s.path);
        s.power=Reflect.apply(fn,self,args);
        assert.equal(typeof s.power,"number",s.path);
        return s.power;
      }
    });
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        const s=current(), {path} = s;
        const wanted=s.rounds[0].result;
        assert.equal(s.index,1,path);
        assert.ok(wanted && s.checks < wanted.length,path);
        assert.equal(args[0],wanted[s.checks],path);
        assert.equal(args[1],wanted[s.checks++],path);
        return Reflect.apply(fn,self,args);
      }
    });
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        const s=current(), {path} = s;
        const row=s.rounds[s.index];
        assert.equal(args[0],ctx[row.error],path);
        assert.equal(s.checks,s.rounds[0].result?.length??0,path);
        s.wait=row.error;
        s.caught=false;
        const out=Reflect.apply(fn,self,args);
        assert.equal(s.caught,true,path);
        s.wait=undefined;
        return out;
      }
    });
  },
  set(ctx,s,fn,self,args) {
    const {path,index} = s;
    const step=s.rounds[index];
    assert.equal(self,s.views[0].view,path);
    assert.deepEqual(Array.from(self),s.expected,path);
    assert.equal(s.wait,step.error,path);
    assert.equal(args.length,1,path);
    const source=args[0];
    assert.ok(Array.isArray(source),path);
    if (step.power) {
      assert.equal(typeof s.power,"number",path);
      assert.deepEqual(Array.from(source),[s.power],path);
    } else if (step.symbol) {
      assert.equal(typeof ctx.s,"symbol",path);
      assert.equal(Symbol.keyFor(ctx.s),undefined,path);
      assert.deepEqual(Array.from(source),[ctx.s],path);
    } else assert.deepEqual(Array.from(source),step.items,path);
    let result;
    s.index++;
    try {
      result=Reflect.apply(fn,self,args);
    } catch (error) {
      assert.ok(step.error,path);
      assert.equal(Object.getPrototypeOf(error),ctx[step.error].prototype,path);
      assert.deepEqual(Array.from(self),s.expected,path);
      s.caught=true;
      throw error;
    }
    assert.ok(step.result,path);
    assert.equal(result,undefined,path);
    assert.deepEqual(Array.from(self),step.result,path);
    s.expected=step.result;
    return result;
  },
  finished(s) {
    assert.equal(s.wait,undefined,s.path);
    assert.equal(s.index,s.rounds.length,s.path);
    assert.equal(s.checks,s.rounds[0].result?.length??0,s.path);
  }
};

function observeContent(ctx,info) {
  const {path,name} = info;
  const success=name==="src-typedarray-big";
  const via=name==="src-typedarray-not-big-throws";
  const input=success?42n:via?1:1n;
  const outerKey=success?"srcTypedArray":via?"littleTypedArray":"bigTypedArray";
  const innerKey=success?"targetTypedArray":via?"bigTypedArray":"littleTypedArray";
  const helper=big=>big?"testWithBigIntTypedArrayConstructors":"testWithTypedArrayConstructors";
  const first=helper(!via), second=helper(info.big);
  const sources=factoryRoster(ctx,!via,false,true);
  const targets=factoryRoster(ctx,info.big,false,!via);
  if (!via && ctx.makeImmutableArrayBuffer) {
    // The inner source text uses new TA(1), ignoring makeCtorArg entirely.
    const kinds=[...new Set(targets.map(x=>x.ctor))];
    for (const ctor of kinds) targets.push({ctor,name:"bound makeImmutableArrayBuffer"});
  }
  if (via) assert.ok(!ctx.ArrayBuffer.prototype.transferToImmutable,path);
  let outer,inner,helpers=0,visited=0,total=0;
  const seen=new Set();
  function direct(s,pair) {
    const wrapped=new Proxy(pair[0],{
      construct(C,args,self) {
        assert.equal(self,wrapped,path);
        assert.deepEqual(Array.from(args),[1],path);
        const view=Reflect.construct(C,args,C);
        s.views.push({view});
        return view;
      }
    });
    return [wrapped,new Proxy(pair[1],{apply(){assert.fail(path);}})];
  }
  function unchanged() {
    const source=outer.views[0].view;
    assert.equal(source,ctx[outerKey],path);
    assert.deepEqual(Array.from(source),[input],path);
    assert.deepEqual(Array.from(new Uint8Array(source.buffer)),outer.bytes,path);
  }
  ctx.TypedArray.prototype.set=new Proxy(ctx.TypedArray.prototype.set,{
    apply(fn,self,args) {
      assert.equal(inner.calls++,0,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],outer.views[0].view,path);
      assert.equal(self,inner.views[0].view,path);
      assert.equal(self,ctx[innerKey],path);
      assert.equal(Object.getPrototypeOf(self),inner.C.prototype,path);
      assert.notEqual(args[0].buffer,self.buffer,path);
      assert.ok(!seen.has(self),path);
      seen.add(self);
      const blank=[info.big?0n:0];
      assert.deepEqual(Array.from(self),blank,path);
      unchanged();
      let result;
      try {
        result=Reflect.apply(fn,self,args);
      } catch (e) {
        assert.ok(!success,path);
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        assert.deepEqual(Array.from(self),blank,path);
        unchanged();
        inner.failed=true;
        throw e;
      }
      assert.ok(success,path);
      assert.equal(result,undefined,path);
      assert.deepEqual(Array.from(self),[input],path);
      unchanged();
      return result;
    }
  });
  for (const key of new Set([first,second])) ctx[key]=new Proxy(ctx[key],{
    apply(fn,self,args) {
      const nested=!!outer;
      assert.equal(key,nested?second:first,path);
      if (nested) {
        assert.equal(outer.helpers++,0,path);
        assert.equal(args.length,1,path);
        const v=outer.views[0].view;
        outer.bytes=Array.from(new Uint8Array(v.buffer));
        unchanged();
      } else {
        assert.equal(helpers++,0,path);
        assert.equal(args.length,4,path);
        assert.equal(args[1],null,path);
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      let cursor=0;
      const roster=nested?targets:sources;
      const callback=new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row=roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          const s={path,info:{big:nested?info.big:!via},C:row.ctor,views:[],calls:0,helpers:0};
          if (nested) inner=s;
          else outer=s;
          const actual=nested&&!via?direct(s,pair):markedInputs(s,pair[1],nested?[1]:[[input]]);
          const result=Reflect.apply(body,receiver,actual);
          assert.equal(s.views.length,1,path);
          assert.equal(s.request,undefined,path);
          unchanged();
          if (nested) {
            assert.equal(inner.calls,1,path);
            assert.equal(!!inner.failed,!success,path);
            inner=undefined;
            total++;
          } else {
            assert.equal(outer.helpers,1,path);
            outer=undefined;
            visited++;
          }
          return result;
        }
      });
      const result=Reflect.apply(fn,self,[callback,...args.slice(1)]);
      assert.equal(cursor,roster.length,path);
      return result;
    }
  });
  return completion=>{
    assert.equal(completion,undefined,path);
    assert.equal(outer,undefined,path);
    assert.equal(inner,undefined,path);
    assert.deepEqual([helpers,visited,total],[1,sources.length,sources.length*targets.length],path);
  };
}

export function typedSetPlan(row,source,harness,profile) {
  typedSetMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) {
    if (profile === "typedSetWidth" && name === "testTypedArray.js") continue;
    assert.equal(sha256(harness.get(name)),digest,name);
  }
  const info = plan(path);
  if (profile === "typedSetContent") return ctx => observeContent(ctx,info);
  if (profile === "typedSetWidth") return ctx => observeWidth(ctx,info);
  if (profile === "typedSetBigInt") return ctx => visitMutable(ctx,info,bigConversion);
  if (profile === "typedSetPrimitive") {
    assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
    return ctx => visitMutable(ctx,info,primitive);
  }
  if (profile === "typedSetSlots") return ctx => observeSlots(ctx,info);
  if (profile === "typedSetTables") {
    assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
    return ctx => observeTables(ctx,info);
  }
  if (profile === "typedSetPayload") {
    assert.equal(sha256(harness.get("nans.js")),"cfc08a1415d798879d544b58e11bee1e368f7ca52e1bbf3652c77737050bc90d",path);
    assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
    return ctx => observePayload(ctx,info);
  }
  if (profile === "typedSetEffects" || profile === "typedSetLate") {
    if (profile === "typedSetLate") assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
    else assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
    return ctx => visitMutable(ctx,info,effectsObserver(info));
  }
  if (profile === "typedSetDetach") {
    assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
    return ctx => visitMutable(ctx,info,detach);
  }
  if (profile === "typedSetGate") return ctx => observeGate(ctx,info);
  assert.fail(path);
}
