import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const file = "test/staging/sm/Date/to-temporal-instant.js";
const limit = 8640000000000000000000n;
const epochs = [-limit,limit,0n], fields = [0,1,-1];
const getters = ["days","hours","microseconds","milliseconds","minutes","months",
  "nanoseconds","seconds","weeks","years"];
const displays = ["-271821-04-20","+275760-09-13","1970-01-01"].map(d=>d+"T00:00:00+00:00[UTC]");
const shifts = [
  ["add",0,0],["subtract",0,0],["add",1,0],["subtract",1,0],
  ["add",0,1],["subtract",0,2],["add",1,2],["subtract",1,1],
  ["add",0,2],["subtract",0,1],["add",1,1],["subtract",1,2],
];
// Date.prototype.toTemporalInstant allocates in the caller's realm on
// the pinned runtime. Invoke the intrinsic from the script's context.
const captured = new Script(`({T:Temporal,H:assert,D:Date,R:RangeError,O:Object,G:globalThis,
  invoke:(fn,self,args)=>Reflect.apply(fn,self,args),
  construct:(fn,args,target)=>Reflect.construct(fn,args,target)})`);

export function dateInstantEdgeSite(path) {
  if (path === file) return {family:"Date",method:"toTemporalInstant",
    profile:"temporalDateInstantEdge",features:["Temporal"]};
}

// This is a second run in an independent realm. Capture all intrinsic
// reads used by the observer before replacing the script-visible entry points.
export function observeDateInstantEdge({path},script,ctx) {
  assert.equal(path,file);
  const {T,H,D,R,O,G,invoke,construct} = captured.runInContext(ctx,{timeout:1000});
  const eq = (actual,want)=>assert.equal(actual,want,path);
  const I = T.Instant, Z = T.ZonedDateTime, U = T.Duration;
  const time = D.prototype.getTime;
  const epoch = Object.getOwnPropertyDescriptor(I.prototype,"epochNanoseconds");
  const ns = x=>invoke(epoch.get,x,[]);
  const fresh = new Set(), errors = new Set(), dates = [], converted = [], direct = [], durations = [];
  const observed = [], expected = [], zoned = [], text = [], comparisons = [...epochs,...displays];
  let expectThrow = false, count = 0, thrown = 0, positive = 0;
  function created(x,proto) {
    eq(Object.getPrototypeOf(x),proto);
    assert.ok(!fresh.has(x),path);
    fresh.add(x);
    return x;
  }
  function returned(fn,self,args,n) {
    eq(expectThrow,n === undefined);
    let value;
    try {
      value = invoke(fn,self,args);
    } catch (err) {
      eq(n,undefined);
      created(err,R.prototype);
      errors.add(err);
      throw err;
    }
    assert.notEqual(n,undefined,path);
    created(value,I.prototype);
    eq(ns(value),n);
    return value;
  }
  G.Date = new Proxy(D,{construct(fn,args,target) {
    const ms = dates.length === 3 ? NaN : Number(epochs[dates.length]/1000000n);
    eq(target,G.Date);
    assert.deepEqual(Array.from(args),[ms],path);
    const d = created(construct(fn,args,target),D.prototype);
    eq(invoke(time,d,[]),ms);
    dates.push(d);
    return d;
  }});
  wrap(D.prototype,"toTemporalInstant",(fn,self,args)=>{
    const k = converted.length;
    eq(dates.length,k+1);
    eq(self,dates[k]);
    eq(args.length,0);
    const v = returned(fn,self,args,epochs[k]);
    converted.push(v);
    return v;
  });
  T.Instant = new Proxy(I,{construct(fn,args,target) {
    eq(target,T.Instant);
    eq(converted.length,3);
    assert.deepEqual(Array.from(args),[epochs[direct.length]],path);
    const v = created(construct(fn,args,target),I.prototype);
    eq(ns(v),args[0]);
    expected.push(converted[direct.length],v);
    direct.push(v);
    return v;
  }});
  wrap(U,"from",(fn,self,args)=>{
    eq(self,U);
    eq(args.length,1);
    const n = fields[durations.length], keys = [];
    const bag = created(args[0],O.prototype);
    assert.deepEqual(Reflect.ownKeys(bag),["nanoseconds"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(bag,"nanoseconds"),
      {value:n,writable:true,enumerable:true,configurable:true},path);
    const arg = new Proxy(bag,{get(o,k,r) { keys.push(k); return Reflect.get(o,k,r); }});
    const d = created(invoke(fn,self,[arg]),U.prototype);
    assert.deepEqual(keys,getters,path);
    eq(d.nanoseconds,n);
    durations.push(d);
    return d;
  });
  Object.defineProperty(I.prototype,"epochNanoseconds",{...epoch,get:new Proxy(epoch.get,{
    apply(fn,self,args) {
      eq(args.length,0);
      eq(self,expected[observed.length]);
      observed.push(self);
      return invoke(fn,self,args);
    },
  })});
  wrap(I.prototype,"toZonedDateTimeISO",(fn,self,args)=>{
    eq(self,expected[zoned.length]);
    assert.deepEqual(Array.from(args),["UTC"],path);
    const v = created(invoke(fn,self,args),Z.prototype);
    eq(v.epochNanoseconds,ns(self));
    eq(v.calendarId,"iso8601");
    eq(v.timeZoneId,"UTC");
    zoned.push(v);
    return v;
  });
  wrap(Z.prototype,"toString",(fn,self,args)=>{
    eq(self,zoned[text.length]);
    eq(args.length,0);
    const s = invoke(fn,self,args);
    eq(s,displays[Math.floor(text.length/2)]);
    text.push(s);
    return s;
  });
  for (const op of ["add","subtract"]) wrap(I.prototype,op,(fn,self,args)=>{
    const [name,i,j] = shifts[count++];
    eq(op,name);
    eq(self,converted[i]);
    eq(args.length,1);
    eq(args[0],durations[j]);
    const delta = BigInt(fields[j]);
    const n = epochs[i] + (op === "add" ? delta : -delta);
    const inRange = -limit <= n && n <= limit;
    if (inRange) comparisons.push(n);
    const result = returned(fn,self,args,inRange ? n : undefined);
    expected.push(result,self);
    return result;
  });
  wrap(H,"sameValue",(fn,self,args)=>{
    eq(self,H);
    eq(args.length,2);
    const value = comparisons[positive++];
    eq(args[0],value);
    eq(args[1],value);
    return invoke(fn,self,args);
  });
  wrap(H,"throws",(fn,self,args)=>{
    eq(self,H);
    eq(args.length,2);
    eq(args[0],R);
    eq(typeof args[1],"function");
    eq(expectThrow,false);
    expectThrow = true;
    const result = invoke(fn,self,args);
    expectThrow = false;
    eq(errors.size,++thrown);
    return result;
  });
  eq(script.runInContext(ctx,{timeout:2000}),undefined);
  assert.deepEqual([dates.length,converted.length,direct.length,durations.length,
    zoned.length,text.length,count,observed.length,expected.length,positive,thrown],
    [4,3,3,3,6,6,12,22,22,14,5],path);
  for (let i=0;i<3;i++) {
    eq(ns(converted[i]),epochs[i]);
    eq(ns(direct[i]),epochs[i]);
    eq(durations[i].nanoseconds,fields[i]);
    eq(invoke(time,dates[i],[]),Number(epochs[i]/1000000n));
  }
}
