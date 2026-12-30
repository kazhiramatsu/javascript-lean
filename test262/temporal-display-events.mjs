import assert from "node:assert/strict";
import { expectedReads, monitorBags } from "./temporal-bag-events.mjs";

const request = /^test\/built-ins\/Temporal\/(Instant|Duration|PlainTime|PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/prototype\/toString\/order-of-operations\.js$/;
export function displayEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  return {family:hit[1],profile:"temporalDisplayEvents",features:["Temporal"]};
}

function order(family) {
  if (["PlainDate","PlainMonthDay","PlainYearMonth"].includes(family)) return ["calendarName"];
  const zone = family === "ZonedDateTime", calendar = zone || family === "PlainDateTime";
  return [...calendar ? ["calendarName"] : [],"fractionalSecondDigits",
    ...zone ? ["offset"] : [],"roundingMode","smallestUnit",
    ...zone ? ["timeZoneName"] : family === "Instant" ? ["timeZone"] : []];
}

export function observeDisplayEvents(row,script,ctx) {
  const {path} = row, {family} = displayEventsSite(path);
  const observed = monitorBags(ctx,path);
  const {T,bags,events,comparisons} = observed;
  const keys = order(family), count = keys.length === 1 ? 1 : 2;
  const proto = T[family].prototype;
  let instance, calls = 0;
  T[family] = new Proxy(T[family],{
    construct(fn,args,newTarget) {
      assert.equal(instance,undefined,path);
      assert.equal(newTarget,T[family],path);
      instance = Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(instance),proto,path);
      return instance;
    },
  });
  proto.toString = new Proxy(proto.toString,{
    apply(fn,self,args) {
      assert.equal(self,instance,path);
      assert.equal(bags.length,calls+1,path);
      assert.equal(comparisons.length,calls,path);
      assert.equal(observed.log.length,0,path);
      assert.equal(events.length,0,path);
      const bag = bags[calls++];
      assert.equal(args.length,1,path);
      assert.equal(args[0],bag.proxy,path);
      assert.equal(bag.name,"options",path);
      assert.deepEqual(Reflect.ownKeys(bag.raw).sort(),[...keys].sort(),path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(typeof value,"string",path);
      assert.deepEqual(events,expectedReads(bag,keys,"toString"),path);
      // Compare the same operation with unwrapped option values.
      assert.equal(value,Reflect.apply(fn,self,[bag.raw]),path);
      if (family === "Instant") {
        const given = bag.raw.timeZone !== undefined;
        assert.equal(given,calls === 1,path);
        assert.deepEqual(Array.from(bag.skip),given ? ["timeZone"] : [],path);
        assert.ok(value.endsWith(given ? "+00:00" : "Z"),path);
      }
      if (count === 2) assert.equal(bag.raw.smallestUnit,calls === 1 ? "millisecond" : undefined,path);
      return value;
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls,count,path);
  assert.equal(comparisons.length,count,path);
  assert.equal(events.length,0,path);
}
