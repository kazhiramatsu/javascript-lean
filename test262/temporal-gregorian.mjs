import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
for (const family of ["PlainDate","PlainDateTime","PlainYearMonth","PlainMonthDay","ZonedDateTime"]) {
  const fields = ["calendarId"];
  if (family !== "PlainMonthDay") fields.push("era","eraYear");
  if (family === "ZonedDateTime") fields.push("timeZoneId");
  for (const field of fields) {
    const features = ["Temporal"];
    if (field === "era" || field === "eraYear") features.push("Intl.Era-monthcode");
    const path = "test/intl402/Temporal/"+family+"/prototype/"+field+"/basic.js";
    sites.set(path,{profile:"temporalGregorian",family,field,features});
  }
}

export const gregorianSite = path => sites.get(path);
const instance = new Script("instance");

export function observeGregorian({path},script,ctx) {
  const {family,field} = gregorianSite(path);
  const T = ctx.Temporal, original = T[family], proto = original.prototype;
  const d = Object.getOwnPropertyDescriptor(proto,field);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
  assert.equal(d.set,undefined,path);
  assert.equal(typeof d.get,"function",path);
  const trace = [];
  let obj, expected;
  const ctor = new Proxy(original,{construct(fn,args,target) {
    assert.equal(target,ctor,path);
    assert.equal(obj,undefined,path);
    const zone = family === "ZonedDateTime";
    const slot = {PlainDate:3,PlainDateTime:9,PlainMonthDay:2,PlainYearMonth:2,ZonedDateTime:2}[family];
    assert.equal(args[slot],"gregory",path);
    const year = zone ? 1970 : args[0];
    if (zone) {
      assert.equal(args[0],0n,path);
      assert.equal(args[1],field.startsWith("era") ? "UTC" : "Europe/Madrid",path);
    }
    expected = {calendarId:args[slot],timeZoneId:args[1],era:year>0?"ce":"bce",
      eraYear:year>0?year:1-year}[field];
    obj = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.equal(Object.hasOwn(obj,field),false,path);
    trace.push("new");
    return obj;
  }});
  T[family] = ctor;
  Object.defineProperty(proto,field,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
    assert.equal(self,obj,path);
    assert.equal(args.length,0,path);
    const actual = Reflect.apply(fn,self,args);
    assert.equal(actual,expected,path);
    trace.push(field);
    return actual;
  }})});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.deepEqual(Array.from(args),[expected,expected],path);
    trace.push("sameValue");
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.equal(instance.runInContext(ctx,{timeout:1000}),obj,path);
  assert.deepEqual(trace,["new",field,"sameValue"],path);
}
