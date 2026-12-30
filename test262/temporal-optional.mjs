import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainTime|PlainDateTime|PlainYearMonth|ZonedDateTime)\/(prototype\/)?(\w+)\/argument-propertybag-optional-properties\.js$/;

export function optionalSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  const span = family === "Duration", date = family === "PlainDate";
  const time = family === "PlainTime", zoned = family === "ZonedDateTime";
  const clock = time || zoned || family === "PlainDateTime";
  const compare = method === "compare", factory = compare || method === "from";
  const elapsed = method === "since" || method === "until";
  const shift = method === "add" || method === "subtract";
  const wrapped = method === "toZonedDateTime";
  const join = wrapped || method === "toPlainDateTime";
  const setTime = method === "withPlainTime";
  if (!!proto === factory) return;
  if (!(shift || (factory && (span || clock)) || (clock && (method === "equals" || elapsed)) ||
      (join && date) || (setTime && clock && !time))) return;
  const helper = elapsed || (span && !compare);
  const input = shift || span ? "Duration" : join || setTime ? "PlainTime" : family;
  const output = helper ? "Duration" : wrapped ? "ZonedDateTime" : join ? "PlainDateTime" : family;
  return { family, method, input, output, compare, factory, wrapped, helper,
    profile:helper ? "temporalOptionalHelper" : "temporalOptional", features:["Temporal"] };
}

const duration = ["days","hours","microseconds","milliseconds","minutes","months",
  "nanoseconds","seconds","weeks","years"];
const clock = ["hour","microsecond","millisecond","minute","nanosecond","second"];
const fields = {
  Duration:duration, PlainTime:clock,
  PlainDateTime:["calendar","day","hour","microsecond","millisecond","minute","month",
    "monthCode","nanosecond","second","year"],
  ZonedDateTime:["calendar","day","hour","microsecond","millisecond","minute","month",
    "monthCode","nanosecond","offset","second","timeZone","year"],
};

function normalized(input,bag) {
  const read = key => {
    if (Object.hasOwn(bag,key)) return bag[key];
    if (key === "monthCode") return undefined;
    if (key === "calendar") return "iso8601";
    if (key === "offset") return "+00:00";
    return 0;
  };
  return fields[input].map(read);
}

function resultFields(family,value) {
  switch (family) {
    case "Duration": return duration.map(k => value[k]);
    case "Instant": return [value.epochNanoseconds];
    case "PlainTime": return clock.map(k => value[k]);
    case "PlainYearMonth": return [value.calendarId,value.year,value.month,value.monthCode];
    case "PlainDate": return [value.calendarId,value.year,value.month,value.day];
    case "PlainDateTime": return [value.calendarId,value.year,value.month,value.day,...clock.map(k => value[k])];
    case "ZonedDateTime": return [value.epochNanoseconds,value.timeZoneId,value.calendarId];
    default: assert.fail(family);
  }
}

// Run in a fresh realm after the unmodified Script. Compare must read the
// very same object twice, including keys that are missing the first time.
export function observeOptional({path},script,ctx) {
  const {family,method,input,output,compare,factory,wrapped} = optionalSite(path);
  const ctor = ctx.Temporal[family];
  const calls = [];
  wrap(factory ? ctor : ctor.prototype,method,(fn,self,args) => {
    if (factory) assert.equal(self,ctor,path);
    else assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
    assert.equal(args.length,compare ? 2 : 1,path);
    if (compare) assert.equal(args[0],args[1],path);
    if (wrapped) {
      assert.deepEqual(Reflect.ownKeys(args[0]).sort(),["plainTime","timeZone"],path);
      assert.equal(args[0].timeZone,"UTC",path);
    }
    const bag = wrapped ? args[0].plainTime : args[0];
    const keys = Reflect.ownKeys(bag), expected = fields[input];
    assert.ok(keys.length > 0 && keys.every(key => expected.includes(key)),path);
    const before = Object.getOwnPropertyDescriptors(bag), trace = [];
    const proxy = new Proxy(bag,{get(target,key,receiver) {
      trace.push(key);
      return Reflect.get(target,key,receiver);
    }});
    const observed = wrapped ? [{plainTime:proxy,timeZone:"UTC"}] : compare ? [proxy,proxy] : [proxy];
    const result = Reflect.apply(fn,self,observed);
    assert.deepEqual(trace,compare ? [...expected,...expected] : expected,path);
    assert.deepEqual(Object.getOwnPropertyDescriptors(bag),before,path);
    let summary;
    if (compare) assert.equal(result,0,path);
    if (method === "equals") assert.equal(typeof result,"boolean",path);
    if (compare || method === "equals") summary = result;
    else {
      assert.equal(Object.getPrototypeOf(result),ctx.Temporal[output].prototype,path);
      assert.ok(result !== self && result !== proxy && result !== bag,path);
      summary = resultFields(output,result);
    }
    calls.push({self,bag,keys,result,summary});
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls.length,2,path);
  const [a,b] = calls;
  assert.equal(a.self,b.self,path);
  assert.notEqual(a.bag,b.bag,path);
  assert.ok(a.keys.length < b.keys.length && a.keys.every(k => b.keys.includes(k)),path);
  assert.deepEqual(normalized(input,a.bag),normalized(input,b.bag),path);
  if (typeof a.result === "object") assert.notEqual(a.result,b.result,path);
  assert.deepEqual(a.summary,b.summary,path);
}
