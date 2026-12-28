import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const compareDigest = "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d";
const root = /^test\/built-ins\/TypedArray\/prototype\/(slice|subarray)\/(BigInt\/)?(.*)\.js$/;

function plan(path) {
  const matched = root.exec(path);
  if (!matched) return;
  const [,method,folder,name] = matched;
  const big = !!folder;
  const start = method === "slice" ? "start" : "begin";
  if (name === "results-with-different-length") return {method,name,big,profile:"typedWindowDiff",path};
  if (/^results-with-(empty|same)-length$/.test(name)) {
    return {method,name,big,profile:"typedWindowSizes",path};
  }
  if ([start,"end"].some(key => ["","-symbol"].some(suffix =>
      name === "return-abrupt-from-"+key+suffix))) {
    return {method,name,big,profile:"typedWindowGate",path};
  }
  if (["infinity","minus-zero","tointeger-end","tointeger-"+start].includes(name)) {
    return {method,name,big,profile:"typedWindow",path};
  }
}

const compares = profile => profile === "typedWindow" || profile === "typedWindowDiff";
export const typedWindowProfile = path => plan(path)?.profile;

export function typedWindowMetadata(row,profile) {
  const {path} = row, info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const features = [...(info.big ? ["BigInt"] : []),
    ...(info.name.endsWith("-symbol") ? ["Symbol"] : []),"TypedArray"];
  const includes = !compares(profile) ? ["testTypedArray.js"] : ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

function requests(ctx,info) {
  const {name} = info;
  if (info.profile === "typedWindowDiff") {
    return [[1],[2],[3],[1,4],[2,4],[3,4],[0,1],[0,2],[0,3],[-1],[-2],[-3],[-1,4],
      [-2,4],[-3,4],[0,-1],[0,-2],[0,-3],[-0,-1],[-0,-2],[-0,-3],[-2,-1],
      [1,-1],[1,-2],[2,-1],[-1,5],[-2,4],[-3,4]];
  }
  if (info.profile === "typedWindowSizes") {
    if (name === "results-with-same-length") return [[0],[-4],[-5],[0,4],[-4,4],[-5,4],[0,5],[-4,5],[-5,5]];
    // The pinned subarray variants repeat [4,4] and [5,4] even
    // though their assertion messages describe end as above length.
    const high = info.method === "slice" ? 5 : 4;
    return [[4],[5],[4,4],[5,4],[4,high],[5,high],[0,0],[-0,-0],[1,0],[-1,0],
      [2,1],[2,2],[2,-2],[-1,-1],[-1,-2],[-2,-2],[0,-4],[-4,-4],[-5,-4],
      [0,-5],[-4,-5],[-5,-5]];
  }
  if (info.profile === "typedWindowGate") {
    const xs = name.endsWith("-symbol") ? [ctx.s] : [ctx.o1,ctx.o2];
    return xs.map(x => name.includes("-end") ? [0,x] : [x]);
  }
  if (name === "infinity") return [[-Infinity],[Infinity],[0,-Infinity],[0,Infinity]];
  if (name === "minus-zero") return [[-0],[-0,4],[0,-0],[-0,-0]];
  const end = name === "tointeger-end";
  const fractions = end ? [0.6,1.1,1.5,-0.6,-1.1,-1.5] : [1.1,1.5,0.6,-1.5,-1.1,-0.6];
  return [false,true,NaN,null,undefined,...fractions,"3",ctx.obj].map(x => end ? [0,x] : [x]);
}

function offset(a,n) {
  const i = Math.trunc(Number(a)) || 0;
  return i < 0 ? Math.max(n+i,0) : Math.min(i,n);
}

// Instrument only the independent observation realm. Retain the actual
// receiver for valueOf and use the value returned by that single call.
function window(ctx,state,fn,self,args) {
  const {path,info,view,cells,C,events} = state;
  const at = args.findIndex(x => x !== null && typeof x === "object");
  const values = Array.from(args);
  let restore;
  if (at !== -1) {
    const obj = args[at];
    assert.equal(obj,ctx.obj,path);
    assert.ok(Object.hasOwn(obj,"valueOf"),path);
    const original = obj.valueOf;
    restore = () => { obj.valueOf = original; };
    obj.valueOf = new Proxy(original,{
      apply(method,receiver,actual) {
        assert.equal(receiver,obj,path);
        assert.equal(actual.length,0,path);
        events.push("valueOf");
        const result = Reflect.apply(method,receiver,actual);
        assert.equal(result,2,path);
        values[at] = result;
        return result;
      }
    });
  }
  let result;
  try {
    result = Reflect.apply(fn,self,args);
  } finally {
    restore?.();
  }
  assert.deepEqual(events,[...(at === -1 ? [] : ["valueOf"]),"constructor","species"],path);
  const start = offset(values[0],cells.length);
  const end = values[1] === undefined ? cells.length : offset(values[1],cells.length);
  const expected = cells.slice(start,end);
  assert.notEqual(result,view,path);
  assert.ok(!state.previous.has(result),path);
  state.previous.add(result);
  assert.equal(Object.getPrototypeOf(result),C.prototype,path);
  assert.equal(result.buffer === view.buffer,info.method === "subarray",path);
  assert.equal(result.byteOffset,info.method === "subarray" ? view.byteOffset + start*C.BYTES_PER_ELEMENT : 0,path);
  assert.equal(result.byteLength,expected.length*C.BYTES_PER_ELEMENT,path);
  if (info.method === "slice") {
    assert.equal(result.buffer.byteLength,result.byteLength,path);
    assert.ok(!state.previous.has(result.buffer),path);
    state.previous.add(result.buffer);
  }
  assert.deepEqual(Array.from(view),cells,path);
  assert.deepEqual(Array.from(result),expected,path);
  state.expected = expected;
  state.result = result;
  if (info.profile === "typedWindowSizes") {
    assert.equal(expected.length,info.name === "results-with-same-length" ? cells.length : 0,path);
    observeSizes(ctx,state,result);
  } else {
    state.phase = "compare";
  }
  return result;
}

// Keep the thrown object from the relevant method. For o2 the inherited
// valueOf must be called first and return the receiver, before toString.
function abrupt(ctx,state,fn,self,args) {
  const {path,info,view,events} = state;
  const value = args.at(-1), symbol = info.name.endsWith("-symbol");
  let thrown, original;
  const restore = [];
  function watch(key,own,throws) {
    assert.equal(Object.hasOwn(value,key),own,path);
    const method = value[key];
    const proxy = new Proxy(method,{
      apply(target,receiver,actual) {
        assert.equal(receiver,value,path);
        assert.equal(actual.length,0,path);
        events.push(key);
        try {
          const result = Reflect.apply(target,receiver,actual);
          assert.ok(!throws,path);
          assert.equal(result,value,path);
          return result;
        } catch (error) {
          if (throws) original = error;
          throw error;
        }
      }
    });
    restore.push(() => own ? (value[key] = method) : Reflect.deleteProperty(value,key));
    value[key] = proxy;
  }
  const second = !symbol && state.rows === 1;
  try {
    if (symbol) {
      assert.equal(typeof value,"symbol",path);
      assert.equal(value.description,"1",path);
    } else {
      watch("valueOf",!second,!second);
      if (second) watch("toString",true,true);
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (error) {
      thrown = error;
    }
  } finally {
    for (const undo of restore.reverse()) undo();
  }
  assert.equal(thrown?.constructor,symbol ? ctx.TypeError : ctx.Test262Error,path);
  if (!symbol) assert.equal(thrown,original,path);
  assert.deepEqual(events,symbol ? [] : second ? ["valueOf","toString"] : ["valueOf"],path);
  assert.deepEqual(Array.from(view),[],path);
  state.phase = "ready";
  state.rows++;
  throw thrown;
}

function inputs(state,make) {
  const {C,path,info} = state;
  const wrapped = new Proxy(make,{
    apply(fn,self,args) {
      assert.equal(state.phase,"input",path);
      assert.equal(args.length,1,path);
      if (info.profile === "typedWindowGate") {
        assert.equal(args[0],0,path);
        state.cells = [];
      } else {
        assert.ok(Array.isArray(args[0]),path);
        state.cells = [40,41,42,43].map(info.big ? BigInt : Number);
        assert.deepEqual(Array.from(args[0]),state.cells,path);
      }
      state.input = Reflect.apply(fn,self,args);
      state.phase = "build";
      return state.input;
    }
  });
  const ctor = new Proxy(C,{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,ctor,path);
      assert.equal(state.phase,"build",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],state.input,path);
      const view = Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      assert.deepEqual(Array.from(view),state.cells,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.buffer.byteLength,view.byteLength,path);
      assert.equal(view.constructor,C,path);
      assert.ok(!Object.hasOwn(view,"constructor"),path);
      // Keep the inherited lookup outside V8's protected fast path.
      Object.defineProperty(view,"constructor",{configurable:true,get() {
        assert.equal(this,view,path);
        state.events.push("constructor");
        return Reflect.get(C.prototype,"constructor",this);
      }});
      state.view = view;
      state.phase = "ready";
      return view;
    }
  });
  return [ctor,wrapped];
}

function observeSizes(ctx,state,result) {
  const {path,expected} = state;
  state.phase = "length";
  const proto = ctx.TypedArray.prototype;
  const get = Object.getOwnPropertyDescriptor(proto,"length").get;
  Object.defineProperty(result,"length",{configurable:true,get() {
    assert.equal(this,result,path);
    assert.equal(state.phase,"length",path);
    const value = Reflect.apply(get,this,[]);
    assert.equal(value,expected.length,path);
    state.phase = "checked-length";
    return value;
  }});
  if (!expected.length) {
    const own = result.hasOwnProperty;
    Object.defineProperty(result,"hasOwnProperty",{configurable:true,value:new Proxy(own,{
      apply(fn,self,args) {
        assert.equal(self,result,path);
        assert.equal(state.phase,"own",path);
        assert.deepEqual(Array.from(args),[0],path);
        const value = Reflect.apply(fn,self,args);
        assert.equal(value,false,path);
        state.phase = "checked-own";
        return value;
      }
    })});
  }
}

function compareSize(state,args) {
  const {path,expected} = state;
  assert.equal(args.length,3,path);
  assert.equal(typeof args[2],"string",path);
  let want;
  if (state.phase === "checked-length") {
    want = expected.length;
    state.phase = want === 0 ? "own" : "index";
    state.index = 0;
  } else if (state.phase === "checked-own") {
    want = false;
    state.phase = "ready";
  } else {
    assert.equal(state.phase,"index",path);
    want = expected[state.index++];
    if (state.index === expected.length) state.phase = "ready";
  }
  assert.equal(args[0],want,path);
  assert.equal(args[1],want,path);
  if (state.phase === "ready") state.rows++;
}

// Each testRes assertion formats its diagnostic argument after compareArray.
// Observe the ordinary default-hint fallback and native join, in that order.
function diagnostics(ctx,current,path) {
  const proto = ctx.TypedArray.prototype;
  for (const op of ["valueOf","toString","join"]) {
    const original = proto[op];
    proto[op] = new Proxy(original,{
      apply(fn,self,args) {
        const state = current();
        assert.equal(state.phase,op,path);
        assert.equal(self,state.result,path);
        assert.equal(args.length,0,path);
        const want = state.expected.map(String).join(",");
        if (op === "toString") state.phase = "join";
        const result = Reflect.apply(fn,self,args);
        if (op === "valueOf") {
          assert.equal(result,self,path);
          state.phase = "toString";
        } else if (op === "join") {
          assert.equal(result,want,path);
          state.phase = "joined";
        } else {
          assert.equal(state.phase,"joined",path);
          assert.equal(result,want,path);
          state.phase = "assert";
        }
        return result;
      }
    });
  }
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      const state = current();
      assert.equal(state.phase,"assert",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.ok(args[1].endsWith(", result: ["+state.expected.map(String).join(",")+"]"),path);
      const result = Reflect.apply(fn,self,args);
      state.rows++;
      state.phase = "ready";
      return result;
    }
  });
}

function observe(ctx,info) {
  const {path,method,big} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  let calls = 0, visits = 0, active;
  const proto = ctx.TypedArray.prototype, key = ctx.Symbol.species;
  const desc = Object.getOwnPropertyDescriptor(ctx.TypedArray,key);
  Object.defineProperty(ctx.TypedArray,key,{...desc,get() {
    assert.equal(active.phase,"invoke",path);
    assert.equal(this,active.C,path);
    active.events.push("species");
    const result = Reflect.apply(desc.get,this,[]);
    assert.equal(result,this,path);
    return result;
  }});
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(active.phase,"ready",path);
      assert.equal(self,active.view,path);
      const expected = active.calls[active.rows];
      assert.equal(args.length,expected.length,path);
      args.forEach((v,i) => assert.equal(v,expected[i],path));
      active.phase = "invoke";
      active.events = [];
      if (info.profile === "typedWindowGate") return abrupt(ctx,active,fn,self,args);
      return window(ctx,active,fn,self,args);
    }
  });
  if (info.profile === "typedWindowSizes") ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      compareSize(active,args);
      return Reflect.apply(fn,self,args);
    }
  });
  if (info.profile === "typedWindowDiff") diagnostics(ctx,() => active,path);
  if (compares(info.profile)) ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(active.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.result,path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),active.expected,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      if (info.profile === "typedWindowDiff") {
        active.phase = "valueOf";
      } else {
        active.rows++;
        active.phase = "ready";
      }
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          assert.equal(active,undefined,path);
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,info,C:row.ctor,phase:"input",rows:0,calls:requests(ctx,info),previous:new Set()};
          const result = Reflect.apply(body,receiver,inputs(active,pair[1]));
          assert.equal(active.phase,"ready",path);
          assert.equal(active.rows,active.calls.length,path);
          assert.deepEqual(Array.from(active.view),active.cells,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.deepEqual([calls,visits],[1,roster.length],path);
  };
}

export function typedWindowPlan(row,source,harness,profile) {
  typedWindowMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  if (compares(info.profile)) assert.equal(sha256(harness.get("compareArray.js")),compareDigest,path);
  return ctx => observe(ctx,info);
}
