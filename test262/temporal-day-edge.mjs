import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const prefix = "test/built-ins/Temporal/ZonedDateTime/prototype/";
const limit = 8_640_000_000_000_000_000_000n;
const low = [[-limit,"-01"],[-limit,"+01"]];
const high = [limit,"-01"];
const expected = new Map([
  ["hoursInDay/get-start-of-day-throws.js",[...low,high]],
  ["hoursInDay/next-day-out-of-range.js",[[limit,"UTC"]]],
  ["round/get-start-of-day-throws.js",[...low,high,[limit,"+00"],[limit,"+01"]]],
  ["round/rounded-date-time-outside-valid-limits.js",[[limit,"+23:59"]]],
  ["startOfDay/throws-if-epoch-nanoseconds-outside-valid-limits.js",[...low,[-limit,"+00"]]],
  ["withPlainTime/get-start-of-day-throws.js",low],
  ["withPlainTime/throws-if-epoch-nanoseconds-outside-valid-limits.js",
    [...low.map(pair=>[...pair,"00:00"]),[limit,"UTC","01:00"]]],
]);

export function dayEdgeSite(path) {
  if (!path.startsWith(prefix)) return;
  const suffix = path.slice(prefix.length), rows = expected.get(suffix);
  if (!rows) return;
  return {family:"ZonedDateTime",method:suffix.split("/")[0],rows,features:["Temporal"],profile:"temporalDayEdge"};
}

const intrinsics = new Script("({T:Temporal,H:assert,R:RangeError})");

// The original script runs separately. Trace the exact constructor
// arguments, inherited lookup, successful comparison and fresh errors.
export function observeDayEdge({path},script,ctx) {
  const {rows,method} = dayEdgeSite(path);
  const {T,H,R} = intrinsics.runInContext(ctx,{timeout:1000});
  const Z = T.ZonedDateTime, proto = Z.prototype;
  const errors = new Set(), receivers = new Set();
  let current, bag, result, pending = false, positive = 0, count = 0;
  const same = () => method === "startOfDay" && rows[count]?.[1] === "+00";
  function inspect(v) {
    const [ns,id] = rows[count];
    assert.equal(Object.getPrototypeOf(v),proto,path);
    assert.equal(v.epochNanoseconds,ns,path);
    assert.equal(v.timeZoneId,id.length === 3 && id !== "UTC" ? id + ":00" : id,path);
    assert.equal(v.calendarId,"iso8601",path);
  }
  T.ZonedDateTime = new Proxy(Z,{construct(fn,args,target) {
    assert.equal(target,T.ZonedDateTime,path);
    assert.equal(current,undefined,path);
    assert.deepEqual(Array.from(args),rows[count].slice(0,2),path);
    current = Reflect.construct(fn,args,target);
    assert.ok(!receivers.has(current),path);
    receivers.add(current);
    inspect(current);
    return current;
  }});
  function invoke(fn,self,args) {
    assert.equal(self,current,path);
    assert.equal(pending,!same(),path);
    inspect(self);
    const reads = [];
    if (method === "round") {
      assert.equal(args.length,1,path);
      bag ??= args[0];
      assert.equal(bag,args[0],path);
      const values = rows.length === 1
        ? {smallestUnit:"minutes",roundingIncrement:10,roundingMode:"ceil"}
        : {smallestUnit:"days"};
      assert.deepEqual({...bag},values,path);
      args = [new Proxy(bag,{get(o,k,r) { reads.push(k); return Reflect.get(o,k,r); }})];
    } else assert.deepEqual(Array.from(args),rows[count].slice(2),path);
    try {
      result = Reflect.apply(fn,self,args);
    } catch (err) {
      assert.ok(!same(),path);
      assert.equal(Object.getPrototypeOf(err),R.prototype,path);
      assert.ok(!errors.has(err),path);
      if (method === "round") assert.deepEqual(reads,["roundingIncrement","roundingMode","smallestUnit"],path);
      errors.add(err);
      inspect(self);
      throw err;
    }
    assert.ok(same(),path);
    assert.notEqual(current,result,path);
    inspect(result);
    return result;
  }
  if (method === "hoursInDay") {
    const d = Object.getOwnPropertyDescriptor(proto,method);
    assert.equal(d.set,undefined,path);
    Object.defineProperty(proto,method,{...d,get:new Proxy(d.get,{apply:invoke})});
  } else wrap(proto,method,invoke);
  wrap(proto,"equals",(fn,self,args)=>{
    assert.ok(same(),path);
    assert.equal(self,result,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],current,path);
    const equal = Reflect.apply(fn,self,args);
    assert.equal(equal,true,path);
    positive++;
    current = undefined;
    count++;
    return equal;
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args[0],R,path);
    assert.ok(!pending && !same(),path);
    pending = true;
    const out = Reflect.apply(fn,self,args);
    pending = false;
    assert.equal(errors.size,++count,path);
    current = undefined;
    return out;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(count,rows.length,path);
  assert.equal(receivers.size,count,path);
  assert.equal(positive,Number(method === "startOfDay"),path);
  assert.equal(errors.size+positive,count,path);
}
