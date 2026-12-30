import assert from "node:assert/strict";
import { Script } from "node:vm";

const file = "test/staging/sm/Date/to-temporal-instant.js";

export function dateInstantEdgeSite(path) {
  if (path === file) return {family:"Date",method:"toTemporalInstant",
    profile:"temporalDateInstantEdge",features:["Temporal"]};
}

// Keep the trap, receiver and intrinsic in the same realm. In particular an
// outer Proxy handler can cause the returned Instant to have a foreign prototype.
// The observer exposes no Node objects or host callbacks to the Script.
const install = new Script(`(() => {
  "use strict";
  const T = Temporal, D = Date, R = RangeError, H = assert;
  let index = 0;
  function eq(a,b) {
    index++;
    if (!Object.is(a,b)) throw new Error("Date / Instant trace mismatch at check " + index);
  }
  function list(a,b) {
    eq(a.length,b.length);
    for (let i=0;i<a.length;i++) eq(a[i],b[i]);
  }
  function wrap(obj,name,apply) {
    const desc = Object.getOwnPropertyDescriptor(obj,name);
    Object.defineProperty(obj,name,{...desc,value:new Proxy(desc.value,{apply})});
  }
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
  const I = T.Instant, Z = T.ZonedDateTime, U = T.Duration;
  const time = D.prototype.getTime;
  const epoch = Object.getOwnPropertyDescriptor(I.prototype,"epochNanoseconds");
  const ns = x=>Reflect.apply(epoch.get,x,[]);
  const fresh = new Set(), errors = new Set(), dates = [], converted = [], direct = [], durations = [];
  const observed = [], expected = [], zoned = [], text = [], comparisons = [...epochs,...displays];
  let expectThrow = false, count = 0, thrown = 0, positive = 0;
  function created(x,proto) {
    eq(Object.getPrototypeOf(x),proto);
    eq(fresh.has(x),false);
    fresh.add(x);
    return x;
  }
  function returned(fn,self,args,n) {
    eq(expectThrow,n === undefined);
    let value;
    try {
      value = Reflect.apply(fn,self,args);
    } catch (err) {
      eq(n,undefined);
      created(err,R.prototype);
      errors.add(err);
      throw err;
    }
    eq(n === undefined,false);
    created(value,I.prototype);
    eq(ns(value),n);
    return value;
  }
  globalThis.Date = new Proxy(D,{construct(fn,args,target) {
    const ms = dates.length === 3 ? NaN : Number(epochs[dates.length]/1000000n);
    eq(target,globalThis.Date);
    list(Array.from(args),[ms]);
    const d = created(Reflect.construct(fn,args,target),D.prototype);
    eq(Reflect.apply(time,d,[]),ms);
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
    list(Array.from(args),[epochs[direct.length]]);
    const v = created(Reflect.construct(fn,args,target),I.prototype);
    eq(ns(v),args[0]);
    expected.push(converted[direct.length],v);
    direct.push(v);
    return v;
  }});
  wrap(U,"from",(fn,self,args)=>{
    eq(self,U);
    eq(args.length,1);
    const n = fields[durations.length], keys = [];
    const bag = created(args[0],Object.prototype);
    list(Reflect.ownKeys(bag),["nanoseconds"]);
    const desc = Object.getOwnPropertyDescriptor(bag,"nanoseconds");
    list([desc.value,desc.writable,desc.enumerable,desc.configurable],[n,true,true,true]);
    const arg = new Proxy(bag,{get(o,k,r) { keys.push(k); return Reflect.get(o,k,r); }});
    const d = created(Reflect.apply(fn,self,[arg]),U.prototype);
    list(keys,getters);
    eq(d.nanoseconds,n);
    durations.push(d);
    return d;
  });
  Object.defineProperty(I.prototype,"epochNanoseconds",{...epoch,get:new Proxy(epoch.get,{
    apply(fn,self,args) {
      eq(args.length,0);
      eq(self,expected[observed.length]);
      observed.push(self);
      return Reflect.apply(fn,self,args);
    },
  })});
  wrap(I.prototype,"toZonedDateTimeISO",(fn,self,args)=>{
    eq(self,expected[zoned.length]);
    list(Array.from(args),["UTC"]);
    const v = created(Reflect.apply(fn,self,args),Z.prototype);
    eq(v.epochNanoseconds,ns(self));
    eq(v.calendarId,"iso8601");
    eq(v.timeZoneId,"UTC");
    zoned.push(v);
    return v;
  });
  wrap(Z.prototype,"toString",(fn,self,args)=>{
    eq(self,zoned[text.length]);
    eq(args.length,0);
    const s = Reflect.apply(fn,self,args);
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
    return Reflect.apply(fn,self,args);
  });
  wrap(H,"throws",(fn,self,args)=>{
    eq(self,H);
    eq(args.length,2);
    eq(args[0],R);
    eq(typeof args[1],"function");
    eq(expectThrow,false);
    expectThrow = true;
    const result = Reflect.apply(fn,self,args);
    expectThrow = false;
    eq(errors.size,++thrown);
    return result;
  });
  return () => {
    list([dates.length,converted.length,direct.length,durations.length,
      zoned.length,text.length,count,observed.length,expected.length,positive,thrown],
      [4,3,3,3,6,6,12,22,22,14,5]);
    for (let i=0;i<3;i++) {
      eq(ns(converted[i]),epochs[i]);
      eq(ns(direct[i]),epochs[i]);
      eq(durations[i].nanoseconds,fields[i]);
      eq(Reflect.apply(time,dates[i],[]),Number(epochs[i]/1000000n));
    }
  };
})()`);

export function observeDateInstantEdge({path},script,ctx) {
  assert.equal(path,file);
  const finish = install.runInContext(ctx,{timeout:1000});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  finish();
}
