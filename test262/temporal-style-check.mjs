import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const paths = /^test\/intl402\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/toLocaleString\/(options-conflict|datestyle-and-timestyle)\.js$/;
const date = ["weekday","era","year","month","day"];
const time = ["hour","minute","second","dayPeriod","fractionalSecondDigits"];
const dateOnly = new Set(["PlainDate","PlainYearMonth","PlainMonthDay"]);
const partial = new Set(["PlainMonthDay","PlainYearMonth"]);

export function styleCheckSite(path) {
  const hit = paths.exec(path);
  if (!hit) return;
  const [,family,key] = hit, both = key === "datestyle-and-timestyle";
  if (both && !dateOnly.has(family) && family !== "PlainTime") return;
  return {family,both,profile:"temporalStyleCheck",
    features:family === "Instant" || family === "ZonedDateTime" ? ["BigInt","Temporal"] : ["Temporal"]};
}

function value(name) {
  if (name === "fractionalSecondDigits") return 3;
  return ["weekday","era","dayPeriod","timeZoneName"].includes(name) ? "short" : "numeric";
}

function plan(family,both) {
  if (both) return [[{dateStyle:"full",timeStyle:"full"},true]];
  const dayOnly = dateOnly.has(family), timeOnly = family === "PlainTime";
  const styles = timeOnly ? ["timeStyle"] : dayOnly ? ["dateStyle"] : ["dateStyle","timeStyle"];
  const fields = family === "PlainMonthDay" ? ["month","day"] :
    family === "PlainYearMonth" ? ["era","year","month"] : dayOnly ? date : timeOnly ? time :
    [...date,...time,...(family === "ZonedDateTime" ? ["timeZoneName"] : [])];
  const work = styles.map(style=>[{[style]:"short"},false]);
  if (timeOnly || dayOnly) work.push([{[timeOnly ? "dateStyle" : "timeStyle"]:"short"},true]);
  for (const key of fields) {
    for (const style of styles) work.push([{[key]:value(key),[style]:"short"},true]);
    for (const style of ["dateStyle","timeStyle"]) work.push([{[key]:value(key),[style]:undefined},false]);
  }
  return work;
}

// Keep the original options and receiver. Inspect own descriptors without
// reading through a proxy or changing how the formatter performs Get.
export function observeStyleCheck({path},script,ctx) {
  const {family,both} = styleCheckSite(path);
  const work = plan(family,both), proto = ctx.Temporal[family].prototype;
  const bags = new Set(), errors = new Set();
  let receiver, inside = false, index = 0;
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.ok(!inside && work[index]?.[1],path);
    assert.equal(args[0],ctx.TypeError,path);
    const before = index;
    inside = true;
    try {
      const result = Reflect.apply(fn,self,args);
      assert.equal(index,before+1,path);
      return result;
    } finally {
      inside = false;
    }
  });
  wrap(proto,"toLocaleString",(fn,self,args)=>{
    assert.ok(index < work.length,path);
    const [options,throws] = work[index++];
    assert.equal(inside,throws,path);
    if (index === 1) receiver = self;
    assert.equal(self,receiver,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],both && partial.has(family) ? "en-u-ca-gregory" : "en",path);
    const bag = args[1];
    assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    assert.deepEqual(Reflect.ownKeys(bag),Object.keys(options),path);
    for (const [key,val] of Object.entries(options))
      assert.deepEqual(Object.getOwnPropertyDescriptor(bag,key),
        {value:val,writable:true,enumerable:true,configurable:true},path);
    let out;
    try {
      out = Reflect.apply(fn,self,args);
    } catch (err) {
      assert.ok(throws && !errors.has(err),path);
      assert.equal(Object.getPrototypeOf(err),ctx.TypeError.prototype,path);
      errors.add(err);
      throw err;
    }
    assert.ok(!throws,path);
    assert.equal(typeof out,"string",path);
    return out;
  });
  script.runInContext(ctx,{timeout:1600});
  assert.equal(index,work.length,path);
  assert.equal(errors.size,work.filter(([,fails])=>fails).length,path);
}
