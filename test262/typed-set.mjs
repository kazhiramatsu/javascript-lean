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

function plan(path) {
  const match = root.exec(path);
  if (!match) return;
  const [,group,name] = match, big = !!group;
  if (gates.has(name)) return {path,name,big,profile:"typedSetGate"};
}

export const typedSetProfile = path => plan(path)?.profile;

export function typedSetMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {name,big} = info;
  const features = [...(big ? ["BigInt"] : []),...(name.endsWith("-symbol") ? ["Symbol"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],[...helpers.keys()]],path);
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
  const {path,big} = info;
  let active, visits = 0, calls = 0;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,false,true);
  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) { return gateCall(ctx,active,fn,self,args); }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      const attempts = gate(ctx,info);
      const inputs = attempts[0].source === "typed" ? attempts.flatMap(x => x.alloc) : attempts[0].alloc;
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {path,info,C:row.ctor,attempts,views:[],index:0};
          const result = Reflect.apply(body,receiver,markedInputs(active,pair[1],inputs));
          assert.equal(active.request,undefined,path);
          assert.equal(active.views.length,inputs.length,path);
          assert.equal(active.index,attempts.length,path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,visits],[1,roster.length],path);
  };
}

export function typedSetPlan(row,source,harness,profile) {
  typedSetMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  if (profile === "typedSetGate") return ctx => observeGate(ctx,info);
  assert.fail(path);
}
