import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
function add(family,file,compare,equals = 0) {
  for (const [operation,count] of [["compare",compare],["prototype/equals",equals]]) {
    if (!count) continue;
    const path = "test/built-ins/Temporal/" + family + "/" + operation + "/" + file + ".js";
    sites.set(path,{profile:"temporalRelations",features:["Temporal"],
      family,count,staticCall:operation === "compare"});
  }
}
add("Instant","basic",0,2);
add("Instant","cross-epoch",6,4);
add("Instant","exhaustive",3);
add("PlainDate","basic",4,3);
add("PlainDate","argument-string",6,2);
add("PlainDate","not-same-object",2);
add("PlainDateTime","basic",6,5);
add("PlainDateTime","exhaustive",19);
add("PlainTime","basic",4,3);
add("PlainTime","exhaustive",13);
add("PlainYearMonth","basic",4,3);
add("PlainYearMonth","compare-reference-day",1,1);
add("ZonedDateTime","basic",3);
add("ZonedDateTime","different-instant-not-equal",0,1);
add("ZonedDateTime","different-time-zone-not-equal",0,1);
export const relationsSite = path => sites.get(path);

function date(s) {
  const [,year,month,day] = /^(\d{4})-(\d\d)-(\d\d)$/.exec(s);
  return [Number(year),Number(month),Number(day)];
}
function clock(v) {
  return [v.hour,v.minute,v.second,v.millisecond,v.microsecond,v.nanosecond];
}
function key(family,v,compare) {
  if (typeof v === "string") {
    assert.equal(family,"PlainDate");
    return date(v);
  }
  if (family === "Instant") return [v.epochNanoseconds];
  if (family === "PlainTime") return clock(v);
  assert.equal(v.calendarId,"iso8601");
  if (family === "ZonedDateTime")
    return compare ? [v.epochNanoseconds] : [v.epochNanoseconds,v.timeZoneId];
  // The reference day is not exposed as a separate getter.
  if (family === "PlainYearMonth") {
    const raw = v.toString({calendarName:"always"});
    const [,iso] = /^(\d{4}-\d\d-\d\d)\[u-ca=iso8601\]$/.exec(raw);
    const fields = date(iso);
    assert.deepEqual(fields.slice(0,2),[v.year,v.month]);
    return fields;
  }
  const fields = [v.year,v.month,v.day];
  return family === "PlainDateTime" ? fields.concat(clock(v)) : fields;
}

const realm = new Script("Temporal");
export function observeRelations({path},script,ctx) {
  const {family,count,staticCall} = sites.get(path);
  const ctor = realm.runInContext(ctx,{timeout:1000})[family];
  const target = staticCall ? ctor : ctor.prototype, name = staticCall ? "compare" : "equals";
  const objects = new Map();
  function read(v) {
    if (typeof v !== "string") {
      assert.equal(Object.getPrototypeOf(v),ctor.prototype,path);
      const value = key(family,v,false);
      if (objects.has(v)) assert.deepEqual(value,objects.get(v),path);
      else objects.set(v,value);
    }
    return key(family,v,staticCall);
  }
  let calls = 0;
  target[name] = new Proxy(target[name],{apply(fn,self,args) {
    assert.ok(++calls <= count,path);
    assert.equal(args.length,staticCall ? 2 : 1,path);
    if (staticCall) assert.equal(self,ctor,path);
    const left = read(staticCall ? args[0] : self);
    const right = read(args.at(-1));
    assert.equal(left.length,right.length,path);
    const i = left.findIndex((value,j)=>value !== right[j]);
    const sign = i === -1 ? 0 : left[i] < right[i] ? -1 : 1;
    const returned = Reflect.apply(fn,self,args);
    assert.equal(returned,staticCall ? sign : sign === 0,path);
    return returned;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(calls,count,path);
  for (const [obj,prior] of objects) assert.deepEqual(key(family,obj,false),prior,path);
}
