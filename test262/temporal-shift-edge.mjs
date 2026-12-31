import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const prefix = "test/built-ins/Temporal/ZonedDateTime/prototype/";
const modes = new Map();
for (const op of ["add","subtract"]) {
  const add = op === "add";
  modes.set(op+"/math-order-of-operations-"+op+"-reject.js","order");
  modes.set(op+"/overflow-"+(add ? "adding-months-to-max" : "subtracting-months-from-min")+"-year.js","overflow");
  modes.set(op+"/throw-when-ambiguous-result-with-reject.js","ambiguous");
  modes.set(op+"/throw-when-intermediate-datetime-outside-valid-limits.js","intermediate");
}

export function shiftEdgeSite(path) {
  if (!path.startsWith(prefix)) return;
  const site = path.slice(prefix.length), kind = modes.get(site);
  if (kind) return {family:"ZonedDateTime",method:site.split("/")[0],kind,
    features:["Temporal"],profile:"temporalShiftEdge"};
}

const globals = new Script("({T:Temporal,H:assert,R:RangeError})");
const fields = ["days","hours","microseconds","milliseconds","minutes","months",
  "nanoseconds","seconds","weeks","years"];
const min = -8640000000000000000000n;
const jan1 = -min - 256n * 86400000000000n;

export function observeShiftEdge({path},script,ctx) {
  const {method,kind} = shiftEdgeSite(path);
  const add = method === "add", two = kind === "overflow";
  const reject = kind === "order" || kind === "ambiguous";
  const {T,H,R} = globals.runInContext(ctx,{timeout:1000});
  const Z = T.ZonedDateTime, D = T.Duration;
  const days = kind === "intermediate" ? (add ? -1 : 1) : 0;
  const order = kind === "order";
  const epochs = two ? (add ? [jan1,min] : [min,jan1])
    : order ? [add ? 1580457600000000000n : 1585641600000000000n]
    : reject ? [add ? 1580511600000000000n : 1585666800000000000n] : [min];
  const zone = order || (kind === "ambiguous" && add) ? "-08:00" : "UTC";
  const errors = new Set(), receivers = new Set();
  let count = 0, inside = false, original, opposite, active, calls = 0;
  function inspect(v) {
    assert.equal(Object.getPrototypeOf(v),Z.prototype,path);
    assert.equal(v.epochNanoseconds,epochs[count],path);
    assert.equal(v.calendarId,"iso8601",path);
    assert.equal(v.timeZoneId,zone,path);
  }
  function remember(v) {
    assert.ok(!inside && !active && !receivers.has(v),path);
    inspect(v);
    receivers.add(v);
    active = v;
    return v;
  }
  T.ZonedDateTime = new Proxy(Z,{construct(fn,args,target) {
    assert.deepEqual(Array.from(args),[epochs[count],zone],path);
    return remember(Reflect.construct(fn,args,target));
  }});
  wrap(Z,"from",(fn,self,args)=>{
    assert.ok(kind === "ambiguous" && !add,path);
    assert.deepEqual(Array.from(args),["2020-03-31T15:00+00:00[UTC]"],path);
    return remember(Reflect.apply(fn,self,args));
  });
  for (const type of ["PlainDate","PlainDateTime"]) {
    wrap(T[type].prototype,"toZonedDateTime",(fn,self,args)=>{
      assert.ok(two && type === (add ? "PlainDate" : "PlainDateTime"),path);
      assert.deepEqual([self.year,self.month,self.day,...args],[275760,1,1,"UTC"],path);
      return remember(Reflect.apply(fn,self,args));
    });
  }
  const values = d=>fields.map(k=>d[k]);
  const expected = order ? [1,0,0,0,0,1,0,0,0,0] : [0,0,0,0,0,5432,0,0,5432,0];
  T.Duration = new Proxy(D,{construct(fn,args,target) {
    assert.ok((two || order) && !inside && !original,path);
    const obj = Reflect.construct(fn,args,target);
    assert.deepEqual(values(obj),expected,path);
    return original = obj;
  }});
  wrap(D.prototype,"negated",(fn,self,args)=>{
    assert.ok(two && inside && count === 1 && !opposite,path);
    assert.equal(self,original,path);
    assert.equal(args.length,0,path);
    opposite = Reflect.apply(fn,self,args);
    assert.notEqual(opposite,self,path);
    assert.deepEqual(values(opposite),expected.map(x=>x ? -x : 0),path);
    assert.deepEqual(values(self),expected,path);
    return opposite;
  });
  wrap(Z.prototype,method,(fn,self,args)=>{
    assert.ok(inside && active && count === calls++,path);
    assert.equal(self,active,path);
    inspect(self);
    const trace = [];
    const record = obj=>new Proxy(obj,{get(o,key,r) {
      trace.push(key);
      return Reflect.get(o,key,r);
    }});
    assert.equal(args.length,reject ? 2 : 1,path);
    const actual = Array.from(args);
    if (two || order) {
      assert.ok(original,path);
      assert.equal(args[0],count ? opposite : original,path);
    } else {
      assert.deepEqual({...args[0]},days ? {days} : {months:1},path);
      actual[0] = record(args[0]);
    }
    if (reject) {
      assert.deepEqual({...args[1]},{overflow:"reject"},path);
      actual[1] = record(args[1]);
    }
    try {
      Reflect.apply(fn,self,actual);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),R.prototype,path);
      assert.ok(!errors.has(err),path);
      assert.deepEqual(trace,[...(two || order ? [] : fields),...(reject ? ["overflow"] : [])],path);
      errors.add(err);
      inspect(self);
      if (original) assert.deepEqual(values(original),expected,path);
      throw err;
    }
    assert.fail(path);
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.ok(!inside && active,path);
    assert.equal(self,H,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],R,path);
    inside = true;
    const out = Reflect.apply(fn,self,args);
    inside = false;
    active = undefined;
    assert.equal(errors.size,++count,path);
    return out;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(count,epochs.length,path);
  assert.equal(calls,count,path);
  assert.equal(receivers.size,count,path);
  assert.equal(!!opposite,two,path);
}
