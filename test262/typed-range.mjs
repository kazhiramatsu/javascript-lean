import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
const compareDigest = "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d";
const root = /^test\/built-ins\/TypedArray\/prototype\/(copyWithin|fill)\/(BigInt\/)?(.*)\.js$/;
const direct = new Set([
  "coerced-values-end",
  "coerced-values-start",
  "coerced-values-target",
  "negative-end",
  "negative-out-of-bounds-end",
  "negative-out-of-bounds-start",
  "negative-out-of-bounds-target",
  "negative-start",
  "negative-target",
  "non-negative-out-of-bounds-end",
  "non-negative-out-of-bounds-target-and-start",
  "non-negative-target-and-start",
  "non-negative-target-start-and-end",
  "undefined-end"
]);

const filled = new Set([
  "coerced-indexes",
  "fill-values-custom-start-and-end",
  "fill-values-relative-end",
  "fill-values-relative-start",
  "fill-values"
]);

function plan(path) {
  const matched = root.exec(path);
  if (!matched) return;
  const [,method,folder,name] = matched;
  const big = !!folder;
  if (method === "copyWithin" && direct.has(name)) {
    return {method,name,big,profile:"typedRange",path};
  }
  if (method === "fill" && filled.has(name)) return {method,name,big,profile:"typedRangeFill",path};
  if (name === "return-this" || name === "get-length-ignores-length-prop" ||
      method === "fill" && name === "fill-values-conversion-once") {
    return {method,name,big,profile:"typedRangeReturn",path};
  }
  const detaches = method === "copyWithin" ? /^coerced-values-(end-detached(-prototype)?|start-detached)$/ :
    /^coerced-(end|start|value)-detach$/;
  if (!big && detaches.test(name)) return {method,name,big,profile:"typedRangeDetach",path};
  const bad = method === "copyWithin" ? /^return-abrupt-from-(end|target|start)(-is-symbol)?$/ :
    /^(fill-values-symbol-throws|return-abrupt-from-((end|start)(-as-symbol)?|set-value))$/;
  if (bad.test(name)) return {method,name,big,profile:"typedRangeGate",path};
}

export const typedRangeProfile = path => plan(path)?.profile;

export function typedRangeMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const features = [...(info.big ? ["BigInt"] : []),
    ...(info.name.includes("symbol") ? ["Symbol"] : []),"TypedArray"];
  const includes = profile === "typedRangeDetach" ? ["testTypedArray.js","detachArrayBuffer.js"] :
    ["typedRangeGate","typedRangeReturn"].includes(profile) ? ["testTypedArray.js"] : ["compareArray.js","testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

// Observe the number-hint fallback for the single ordinary argument {}.
// Temporary forwarding traps are installed only in the monitored realm.
function withBlank(value,path,invoke) {
  const proto = Object.getPrototypeOf(value);
  assert.deepEqual(Reflect.ownKeys(value),[],path);
  const events = [];
  const defaults = {valueOf:proto.valueOf,toString:proto.toString};
  try {
    for (const [name,original] of Object.entries(defaults)) {
      proto[name] = new Proxy(original,{
        apply(fn,self,args) {
          if (self !== value) return Reflect.apply(fn,self,args);
          assert.equal(args.length,0,path);
          events.push(name);
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,name === "valueOf" ? self : "[object Object]",path);
          return result;
        }
      });
    }
    const result = invoke();
    assert.deepEqual(events,["valueOf","toString"],path);
    return result;
  } finally {
    for (const [name,original] of Object.entries(defaults)) proto[name] = original;
  }
}

function offset(a,n) {
  const i = Math.trunc(Number(a)) || 0;
  return i < 0 ? Math.max(n+i,0) : Math.min(i,n);
}

function copy(state,fn,self,args) {
  const {path,view,cells} = state;
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  assert.ok(args.length === 2 || args.length === 3,path);
  const blank = args[0] !== null && typeof args[0] === "object";
  const xs = cells.slice();
  const n = xs.length;
  const to = blank ? 0 : offset(args[0],n);
  const from = offset(args[1],n);
  const stop = args[2] === undefined ? n : offset(args[2],n);
  const count = Math.min(n-to,stop-from);
  for (let i=0; i<count; i++) xs[to+i] = cells[from+i];
  const invoke = () => Reflect.apply(fn,self,args);
  const result = blank ? withBlank(args[0],path,invoke) : invoke();
  assert.equal(result,self,path);
  assert.deepEqual(Array.from(self),xs,path);
  state.expected = xs;
  state.phase = "check";
  return result;
}

function fill(state,fn,self,args) {
  const {path,view,cells,info} = state;
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  assert.ok(1 <= args.length && args.length <= 3,path);
  const xs = cells.slice();
  const value = info.big ? BigInt(args[0]) : Number(args[0]);
  const start = offset(args[1],xs.length);
  const stop = args[2] === undefined ? xs.length : offset(args[2],xs.length);
  for (let i=start; i<stop; i++) xs[i] = value;
  const result = Reflect.apply(fn,self,args);
  assert.equal(result,self,path);
  assert.deepEqual(Array.from(view),xs,path);
  state.expected = xs;
  state.phase = "check";
  return result;
}

function badPosition(info) {
  const {name,big,method} = info;
  const copy = method === "copyWithin", symbolic = name.includes("symbol");
  const before = copy ? 0 : big ? 1n : 1;
  let marked, sample = 0, second = false;
  if (name.includes("-end")) marked = [before,0,"bad"];
  else if (name.includes("-start")) {
    second = copy && !symbolic;
    marked = second ? [before,"bad","later"] : [before,"bad"];
  } else if (copy) marked = symbolic ? ["bad",0] : ["bad"];
  else {
    sample = symbolic ? 1 : [big ? 42n : 42];
    marked = ["bad"];
  }
  return {symbolic,sample,marked,second};
}

function intercept(ctx,state,fn,self,args) {
  const {path,view,info,cells} = state;
  const {symbolic,marked,second} = badPosition(info);
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  assert.equal(args.length,marked.length,path);
  const log = [], restore = [];
  let thrown, first;
  try {
    for (let i=0;i<args.length;i++) {
      const expected = marked[i], v = args[i];
      if (expected !== "bad" && expected !== "later") {
        assert.equal(v,expected,path);
        continue;
      }
      if (symbolic) {
        assert.equal(typeof v,"symbol",path);
        const key = info.method === "copyWithin" || marked.length === 1 ? "s" :
          marked.length === 2 ? "start" : "end";
        assert.equal(v,ctx[key],path);
        assert.equal(v.description,"1",path);
        continue;
      }
      if (expected === "later") assert.equal(v,ctx.err,path);
      if (info.method === "fill" && marked.length > 1) {
        assert.equal(v,ctx[marked.length === 2 ? "start" : "end"],path);
      }
      if (expected === "bad" && info.method === "copyWithin" && (second || marked.length === 1)) assert.equal(v,ctx.o,path);
      assert.ok(Object.hasOwn(v,"valueOf"),path);
      const original = v.valueOf;
      restore.push(() => { v.valueOf = original; });
      v.valueOf = new Proxy(original,{
        apply(impl,receiver,actual) {
          log.push(expected);
          assert.equal(receiver,v,path);
          assert.equal(actual.length,0,path);
          try {
            return Reflect.apply(impl,receiver,actual);
          } catch (err) {
            if (expected === "bad") first = err;
            throw err;
          }
        }
      });
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (err) {
      thrown = err;
    }
  } finally {
    for (const undo of restore.reverse()) undo();
  }
  assert.equal(thrown?.constructor,symbolic ? ctx.TypeError : ctx.Test262Error,path);
  if (!symbolic) assert.equal(thrown,first,path);
  assert.deepEqual(log,symbolic ? [] : ["bad"],path);
  assert.deepEqual(Array.from(view),cells,path);
  state.phase = "input";
  state.rows++;
  throw thrown;
}

function detachInputs(state,input) {
  const {path,info} = state;
  if (info.method === "fill") {
    assert.equal(input,10,path);
    state.cells = Array(10).fill(0);
  } else {
    assert.equal(state.source,input,path);
    assert.ok(Array.isArray(input),path);
    assert.equal(input.length,10000,path);
    state.cells = Array(10000).fill(7);
    assert.deepEqual(Array.from(input),state.cells,path);
  }
}

function detachHooks(ctx,current) {
  const array = ctx.Array.prototype;
  array.fill = new Proxy(array.fill,{
    apply(fn,self,args) {
      const state = current();
      if (state?.info.method !== "copyWithin" || state.phase !== "input" || self.length !== 10000) {
        return Reflect.apply(fn,self,args);
      }
      const {path} = state;
      assert.equal(state.source,undefined,path);
      assert.equal(Object.keys(self).length,0,path);
      assert.deepEqual(Array.from(args),[7,0],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(Object.keys(self).length,10000,path);
      state.source = self;
      return result;
    }
  });
  ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
    apply(fn,self,args) {
      const {view,path,events} = current();
      assert.equal(args.length,1,path);
      assert.equal(args[0],view.buffer,path);
      assert.equal(args[0].detached,false,path);
      assert.deepEqual(events,["valueOf"],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(args[0].detached,true,path);
      events.push("detach");
      return result;
    }
  });
  ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf,{
    apply(fn,self,args) {
      const state = current();
      if (state?.view === undefined || args[0] !== state.view) return Reflect.apply(fn,self,args);
      const {view,source,events,path} = state;
      assert.equal(args.length,2,path);
      assert.equal(args[1],source,path);
      assert.equal(view.buffer.detached,true,path);
      assert.deepEqual(events,["valueOf","detach"],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,view,path);
      assert.equal(Object.getPrototypeOf(view),source,path);
      events.push("prototype");
      return result;
    }
  });
}

function detachCall(ctx,state,fn,self,args) {
  const {path,info,view} = state;
  const copy = info.method === "copyWithin";
  const change = info.name.endsWith("-prototype");
  const index = info.name.includes("-start-") ? 1 : info.name.includes("-end-") ? 2 : 0;
  const returned = copy ? (change ? 101 : index === 1 ? 100 : 900) : [0x77,0,10][index];
  const values = copy ? [0,100,1000] : [0x77,0,10];
  assert.equal(state.phase,"ready",path);
  assert.equal(self,view,path);
  assert.equal(args.length,3,path);
  const holder = args[index];
  for (let i=0;i<args.length;i++) if (i !== index) assert.equal(args[i],values[i],path);
  const buffer = view.buffer;
  const getter = Object.getOwnPropertyDescriptor(ctx.TypedArray.prototype,"buffer").get;
  const original = holder.valueOf;
  const events = state.events = [];
  holder.valueOf = new Proxy(original,{
    apply(impl,receiver,actual) {
      assert.equal(receiver,holder,path);
      assert.equal(actual.length,0,path);
      events.push("valueOf");
      const result = Reflect.apply(impl,receiver,actual);
      assert.equal(result,returned,path);
      events.push("returned");
      return result;
    }
  });
  let thrown;
  try {
    Reflect.apply(fn,self,args);
  } catch (e) {
    thrown = e;
  } finally {
    holder.valueOf = original;
  }
  assert.equal(thrown?.constructor,ctx.TypeError,path);
  assert.deepEqual(events,["valueOf","detach",...(change ? ["prototype"] : []),"returned"],path);
  assert.equal(Reflect.apply(getter,self,[]),buffer,path);
  assert.equal(buffer.detached,true,path);
  state.phase = "input";
  state.rows++;
  throw thrown;
}

function inputs(state,make) {
  const {C,path} = state;
  const wrapped = new Proxy(make,{
    apply(fn,self,args) {
      assert.equal(state.phase,"input",path);
      assert.equal(args.length,1,path);
      if (state.info.profile === "typedRangeDetach") {
        detachInputs(state,args[0]);
      } else if (state.info.profile === "typedRangeGate") {
        const {sample} = badPosition(state.info);
        if (Array.isArray(sample)) {
          assert.ok(Array.isArray(args[0]),path);
          assert.deepEqual(Array.from(args[0]),sample,path);
          state.cells = sample;
        } else {
          assert.equal(args[0],sample,path);
          state.cells = Array(sample).fill(state.info.big ? 0n : 0);
        }
      } else {
        assert.ok(Array.isArray(args[0]),path);
        state.cells = Array.from(args[0]);
      }
      state.input = Reflect.apply(fn,self,args);
      state.phase = "build";
      return state.input;
    }
  });
  const ctor = new Proxy(C,{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,ctor,path);
      if (args.length === 0) {
        assert.equal(state.info.name,"fill-values",path);
        assert.equal(state.phase,"input",path);
        assert.equal(state.rows,0,path);
        state.cells = [];
      } else {
        assert.equal(state.phase,"build",path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],state.input,path);
      }
      const view = Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      assert.deepEqual(Array.from(view),state.cells,path);
      state.view = view;
      state.phase = "ready";
      return view;
    }
  });
  return [ctor,wrapped];
}

function observe(ctx,info) {
  const {path,method,big} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,false,true);
  let calls = 0, visits = 0, active, total;
  const detaching = info.profile === "typedRangeDetach";
  if (detaching) detachHooks(ctx,() => active);
  const gate = detaching || info.profile === "typedRangeGate";
  const proto = ctx.TypedArray.prototype;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      if (detaching) return detachCall(ctx,active,fn,self,args);
      if (gate) return intercept(ctx,active,fn,self,args);
      if (method === "fill") return fill(active,fn,self,args);
      return copy(active,fn,self,args);
    }
  });
  if (!gate) ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(active.phase,"check",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.view,path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),active.expected,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      active.rows++;
      active.phase = "input";
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          assert.equal(active,undefined,path);
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,info,C:row.ctor,phase:"input",rows:0};
          const result = Reflect.apply(body,receiver,inputs(active,pair[1]));
          assert.equal(active.phase,"input",path);
          assert.ok(active.rows > 0,path);
          if (gate) assert.equal(active.rows,1,path);
          total ??= active.rows;
          assert.equal(active.rows,total,path);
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
  };
}

// Identity, poisoned length and once-only value conversion. The
// pristine length getter stays available after all three installations.
function observeReturn(ctx,info) {
  const {method,big,path,name} = info;
  const hidden = name === "get-length-ignores-length-prop";
  const counter = name === "fill-values-conversion-once";
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,hidden,!hidden);
  const proto = ctx.TypedArray.prototype;
  const lengthOf = Object.getOwnPropertyDescriptor(proto,"length").get;
  const scalar = n => big ? BigInt(n) : n;
  let calls = 0, visits = 0, definitions = 0, reads = 0, active;
  if (hidden) ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      const [target,key,d] = args;
      if (key !== "length" || typeof d?.get !== "function") return Reflect.apply(fn,self,args);
      const first = definitions++ === 0;
      if (first) {
        assert.equal(target,proto,path);
        assert.equal(active,undefined,path);
      } else {
        assert.equal(target,active.defined++ === 0 ? active.C.prototype : active.view,path);
      }
      const original = d.get;
      d.get = new Proxy(original,{
        apply(get,receiver,actual) {
          reads++;
          return Reflect.apply(get,receiver,actual);
        }
      });
      const result = Reflect.apply(fn,self,args);
      const fresh = Object.getOwnPropertyDescriptor(target,key);
      assert.equal(result,target,path);
      assert.equal(fresh.get,d.get,path);
      assert.equal(fresh.set,undefined,path);
      assert.equal(fresh.configurable,first,path);
      assert.equal(fresh.enumerable,false,path);
      return result;
    }
  });
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const {view,index,values} = active;
      assert.equal(self,view,path);
      assert.equal(active.phase,"invoke",path);
      const expected = values.slice();
      let conversion = 0;
      if (counter) {
        assert.equal(args.length,1,path);
        const box = args[0], original = box.valueOf;
        assert.ok(Object.hasOwn(box,"valueOf"),path);
        box.valueOf = new Proxy(original,{
          apply(impl,receiver,actual) {
            assert.equal(receiver,box,path);
            assert.equal(actual.length,0,path);
            assert.equal(conversion++,0,path);
            const answer = Reflect.apply(impl,receiver,actual);
            assert.equal(answer,scalar(1),path);
            return answer;
          }
        });
        expected.fill(scalar(1));
      } else if (method === "fill") {
        const x = scalar(index === 0 ? 1 : 7);
        assert.deepEqual(Array.from(args),hidden ? [x,0] : [x],path);
        expected.fill(x);
      } else {
        assert.deepEqual(Array.from(args),[index,0],path);
        for (let i=index;i<expected.length;i++) expected[i] = values[i-index];
      }
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      assert.equal(conversion,Number(counter),path);
      assert.equal(Reflect.apply(lengthOf,self,[]),expected.length,path);
      assert.deepEqual(expected.map((_,i) => self[i]),expected,path);
      active.index++;
      active.phase = "input";
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args[1],null,path);
      assert.equal(args.length,hidden ? 3 : 4,path);
      if (hidden) assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      else {
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      const run = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const {ctor:C,name:factory} = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,factory,path);
          const init = counter ? [2] : hidden ? [method === "fill" ? 1 : null] :
            [null,method === "fill" ? 42 : [1,2,3].map(scalar)];
          active = {C,index:0,phase:"input",defined:0};
          const make = new Proxy(pair[1],{
            apply(impl,receiver,argumentsList) {
              assert.equal(active.phase,"input",path);
              const item = init[active.index];
              assert.equal(argumentsList.length,1,path);
              if (Array.isArray(item)) assert.deepEqual(Array.from(argumentsList[0]),item,path);
              else assert.equal(argumentsList[0],item,path);
              active.argument = Reflect.apply(impl,receiver,argumentsList);
              active.phase = "create";
              return active.argument;
            }
          });
          const ctor = new Proxy(C,{
            construct(impl,argumentsList,newTarget) {
              assert.equal(newTarget,ctor,path);
              const item = init[active.index];
              if (item === null) {
                assert.equal(active.phase,"input",path);
                assert.equal(argumentsList.length,0,path);
              } else {
                assert.equal(active.phase,"create",path);
                assert.equal(argumentsList.length,1,path);
                assert.equal(argumentsList[0],active.argument,path);
              }
              const view = Reflect.construct(impl,argumentsList,impl);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              assert.notEqual(view,active.view,path);
              active.values = Array.isArray(item) ? item : Array(item ?? 0).fill(scalar(0));
              assert.equal(Reflect.apply(lengthOf,view,[]),active.values.length,path);
              assert.deepEqual(active.values.map((_,i) => view[i]),active.values,path);
              active.phase = "invoke";
              active.view = view;
              return view;
            }
          });
          const result = Reflect.apply(body,receiver,[ctor,make]);
          assert.equal(active.index,init.length,path);
          assert.equal(active.phase,"input",path);
          assert.equal(active.defined,hidden ? 2 : 0,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[run,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([calls,visits,reads,definitions],[1,roster.length,0,hidden ? 1+visits*2 : 0],path);
  };
}

export function typedRangePlan(row,source,harness,profile) {
  typedRangeMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  if (profile === "typedRangeReturn") return ctx => observeReturn(ctx,info);
  if (profile === "typedRangeDetach") assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
  else if (profile !== "typedRangeGate") assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
  return ctx => observe(ctx,info);
}
