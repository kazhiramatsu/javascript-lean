import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pathRE = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/toString\/(options-object|roundingmode-(?:ceil|floor|expand|trunc|halfEven|halfCeil|halfFloor|halfExpand|halfTrunc|undefined)|calendarname-(?:always|auto|critical|never|undefined)|smallestunit-undefined)\.js$/;
const clock = ["fractionalSecondDigits","roundingMode","smallestUnit"];
const calendar = ["calendarName"];
export const displayOrder = {
  Duration:clock, Instant:[...clock,"timeZone"], PlainDate:calendar, PlainDateTime:[...calendar,...clock],
  PlainMonthDay:calendar, PlainTime:clock, PlainYearMonth:calendar,
  ZonedDateTime:["calendarName","fractionalSecondDigits","offset","roundingMode","smallestUnit","timeZoneName"],
};

export function stringPrecisionSite(path) {
  const hit = pathRE.exec(path);
  if (!hit) return;
  const [,family,key] = hit;
  if (key.startsWith("calendarname-") && !displayOrder[family].includes("calendarName")) return;
  if (key !== "options-object" && !key.startsWith("calendarname-") && !displayOrder[family].includes("smallestUnit")) return;
  if (family === "Duration" && key.startsWith("roundingmode-") &&
      !/^roundingmode-(ceil|floor|trunc|halfExpand|undefined)$/.test(key)) return;
  const count = key === "options-object" ? 2 : key.startsWith("calendarname-") ? 1 :
    key === "smallestunit-undefined" ? 4 : key === "roundingmode-undefined" || family === "Duration" ? 6 : 7;
  return {family,key,count,profile:"temporalStringPrecision",features:["Temporal"]};
}

// A second execution supplies transparent observers only for the
// option bags. Both the returned primitive and its use by the next
// assertion must agree with the original Script.
export function observeStringPrecision({path},script,ctx) {
  const {family,key,count} = stringPrecisionSite(path);
  const proto = ctx.Temporal[family].prototype;
  const bags = new Set();
  let instance, pending, seen = 0;
  wrap(proto,"toString",(fn,self,args)=>{
    assert.equal(Object.getPrototypeOf(self),proto,path);
    instance ??= self;
    assert.equal(instance,self,path);
    assert.equal(pending,undefined,path);
    assert.equal(args.length,1,path);
    const [bag] = args, reads = [];
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    const callable = key === "options-object" && seen === 1;
    assert.equal(typeof bag,callable ? "function" : "object",path);
    assert.equal(Object.getPrototypeOf(bag),callable ? ctx.Function.prototype : ctx.Object.prototype,path);
    const before = Object.getOwnPropertyDescriptors(bag);
    const tracked = new Proxy(bag,{
      get(obj,name,receiver) {
        assert.equal(receiver,tracked,path);
        reads.push(name);
        return Reflect.get(obj,name,receiver);
      }
    });
    pending = Reflect.apply(fn,self,[tracked]);
    assert.equal(typeof pending,"string",path);
    assert.deepEqual(reads,displayOrder[family],path);
    assert.deepEqual(Object.getOwnPropertyDescriptors(bag),before,path);
    return pending;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(typeof pending,"string",path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],pending,path);
    const result = Reflect.apply(fn,self,args);
    pending = undefined;
    seen++;
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(pending,undefined,path);
  assert.equal(bags.size,count,path);
  assert.equal(seen,count,path);
}
