// Run the unchanged Script again in an independent realm. Pair each
// inherited read with its immediate SameValue assertion. A typeof
// assertion must repeat the read on the same instance.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Instant|Duration|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|PlainMonthDay|ZonedDateTime)\/prototype\/(\w+)\/(basic|blank-duration)\.js$/;
const fields = new Set([
  "years", "months", "weeks", "days", "hours", "minutes",
  "seconds", "milliseconds", "microseconds", "nanoseconds", "sign", "blank",
  "year", "month", "day", "hour", "minute", "second",
  "millisecond", "microsecond", "nanosecond", "epochMilliseconds", "epochNanoseconds", "calendarId",
  "era", "eraYear", "monthCode", "dayOfWeek", "dayOfYear", "weekOfYear",
  "yearOfWeek", "daysInWeek", "daysInMonth", "daysInYear", "monthsInYear", "inLeapYear",
  "timeZoneId", "offset", "offsetNanoseconds", "hoursInDay",
]);
const locals = new Script("({Temporal, assert})");
const epoch = k => k === "epochMilliseconds" || k === "epochNanoseconds";

export function accessorPath(path) {
  const entry = shape.exec(path);
  if (!entry || !fields.has(entry[2])) return false;
  const [,family,key] = entry;
  if (["blank","weekOfYear","yearOfWeek","daysInWeek","daysInMonth",
       "offset","offsetNanoseconds","hoursInDay"].includes(key)) return false;
  if (family === "ZonedDateTime" && ["daysInYear","inLeapYear","dayOfYear"].includes(key)) return false;
  if (family === "PlainDate" && ["dayOfWeek","dayOfYear"].includes(key)) return false;
  return true;
}

export function accessorFeatures(path) {
  assert.ok(accessorPath(path),path);
  return epoch(shape.exec(path)[2]) ? ["BigInt","Temporal"] : ["Temporal"];
}

export function observeAccessor({path},script,ctx) {
  assert.ok(accessorPath(path),path);
  const [,name,key] = shape.exec(path);
  const {Temporal:T,assert:harness} = locals.runInContext(ctx,{timeout:1000});
  const proto = T[name].prototype;
  const descriptor = Object.getOwnPropertyDescriptor(proto,key);
  assert.equal(typeof descriptor?.get,"function",path);
  assert.equal(descriptor.set,undefined,path);
  assert.equal(descriptor.enumerable,false,path);
  assert.equal(descriptor.configurable,true,path);
  const check = Object.getOwnPropertyDescriptor(harness,"sameValue");
  const seen = new WeakSet();
  let reads = 0, assertions = 0, previous, observed;
  const getter = new Proxy(descriptor.get,{
    apply(target,receiver,args) {
      assert.equal(reads,assertions,path);
      assert.equal(Object.getPrototypeOf(receiver),proto,path);
      assert.equal(Object.hasOwn(receiver,key),false,path);
      assert.equal(args.length,0,path);
      const value = Reflect.apply(target,receiver,args);
      if (epoch(key) && reads % 2) {
        assert.equal(receiver,previous.receiver,path);
        assert.ok(Object.is(value,previous.value),path);
        observed = typeof value;
      } else {
        assert.ok(!seen.has(receiver),path);
        seen.add(receiver);
        previous = {receiver,value};
        observed = value;
      }
      reads++;
      return value;
    }
  });
  const same = new Proxy(check.value,{
    apply(target,receiver,args) {
      assert.equal(receiver,harness,path);
      assert.equal(reads,assertions+1,path);
      assert.ok(Object.is(args[0],observed),path);
      assert.ok(Object.is(args[1],observed),path);
      assertions++;
      return Reflect.apply(target,receiver,args);
    }
  });
  try {
    Object.defineProperty(proto,key,{...descriptor,get:getter});
    Object.defineProperty(harness,"sameValue",{...check,value:same});
    script.runInContext(ctx,{timeout:1000});
    assert.ok(reads > 0,path);
    assert.equal(reads,assertions,path);
    if (epoch(key)) assert.equal(reads % 2,0,path);
  } finally {
    Object.defineProperty(harness,"sameValue",check);
    Object.defineProperty(proto,key,descriptor);
  }
}
