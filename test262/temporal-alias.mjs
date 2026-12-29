import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(?:(from|prototype\/(?:withCalendar|equals|since|until))\/)?canonicalize-calendar\.js$/;

export function aliasSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const family = hit[1], operation = hit[2]?.split("/").at(-1) ?? "constructor";
  if (family === "PlainMonthDay" && ["since","until","withCalendar"].includes(operation)) return;
  if (family === "PlainYearMonth" && operation === "withCalendar") return;
  return {family, operation};
}

export function validateAlias(row) {
  const site = aliasSite(row.path);
  assert.ok(site,row.path);
  const era = site.family === "PlainDate" && ["from","since"].includes(site.operation);
  assert.deepEqual(row.features,era ? ["Temporal","Intl.Era-monthcode"] : ["Temporal"],row.path);
}

const civil = "islamic-civil";
const spellings = new Map([["islamicc",civil],["ethiopic-amete-alem","ethioaa"]]);
const slot = {PlainDate:3,PlainDateTime:9,PlainMonthDay:2,PlainYearMonth:2,ZonedDateTime:2};
const own = Object.getOwnPropertyDescriptor;

function wrap(holder,key,apply) {
  const d = own(holder,key);
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}

// The unmodified script has already completed in its own realm. In a
// fresh realm retain the native operations behind each observation.
export function observeAlias(row,script,original,ctx) {
  const {path} = row;
  const {family,operation:op} = aliasSite(path);
  const C = ctx.Temporal[family], P = C.prototype, D = ctx.Temporal.Duration;
  const rawFrom = C.from, equal = P.equals, get = own(P,"calendarId").get;
  const ctor = op === "constructor", replace = op === "withCalendar", from = op === "from";
  const loop = !ctor && !replace, reading = ctor || replace || from;
  const distinct = new Set();
  let instance, prior, expected, answer, input;
  let made = 0, calls = 0, reads = 0, claims = 0, loops = 0, visits = 0;

  function check(value,id) {
    assert.equal(Object.getPrototypeOf(value),P,path);
    assert.equal(Reflect.apply(get,value,[]),id,path);
    if (family === "ZonedDateTime") assert.equal(value.timeZoneId,"UTC",path);
  }
  function fresh(value) {
    assert.ok(!distinct.has(value),path);
    distinct.add(value);
  }
  function converted(arg) {
    if (typeof arg === "string") {
      assert.ok(arg.endsWith("[u-ca=islamicc]"),path);
    } else {
      assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
      for (const k of Reflect.ownKeys(arg)) {
        const v = own(arg,k);
        assert.ok("value" in v && v.enumerable && v.configurable && v.writable,path);
      }
      assert.equal(arg.calendar,"islamicc",path);
    }
    const x = Reflect.apply(rawFrom,C,[arg]);
    check(x,civil);
    if (prior) assert.equal(Reflect.apply(equal,prior,[x]),true,path);
    prior=x;
    return x;
  }

  const proxy = new Proxy(C,{construct(target,args,newTarget) {
    assert.equal(newTarget,proxy,path);
    assert.ok(!from && made < (ctor ? 2 : 1),path);
    if (ctor) assert.equal(claims,made,path);
    const id = args[slot[family]];
    const canonical = ctor ? (made ? "ethioaa" : civil) : replace ? "iso8601" : civil;
    if (ctor) assert.equal(spellings.get(id),canonical,path);
    else assert.equal(id,replace ? undefined : civil,path);
    const x = Reflect.construct(target,args,newTarget);
    made++;
    check(x,canonical);
    fresh(x);
    instance=x;
    if (ctor) { expected=canonical; answer=x; }
    return x;
  }});
  ctx.Temporal[family]=proxy;

  if (loop) wrap(ctx.Array.prototype,"forEach",(fn,self,args)=>{
    assert.equal(++loops,1,path);
    assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
    assert.equal(self.length,2,path);
    assert.equal(args.length,1,path);
    assert.equal(typeof self[0],"string",path);
    assert.equal(typeof self[1],"object",path);
    const callback = new Proxy(args[0],{apply(cb,that,values) {
      const index = visits++;
      assert.equal(values.length,3,path);
      assert.equal(values[1],index,path);
      assert.equal(values[2],self,path);
      assert.equal(values[0],self[index],path);
      input=values[0];
      const result=Reflect.apply(cb,that,values);
      assert.equal(result,undefined,path);
      assert.equal(calls,visits,path);
      assert.equal(claims,visits,path);
      input=undefined;
      return result;
    }});
    return Reflect.apply(fn,self,[callback]);
  });

  if (!ctor) wrap(from ? C : P,op,(fn,self,args)=>{
    assert.equal(args.length,1,path);
    assert.equal(claims,calls,path);
    assert.equal(self,from ? proxy : instance,path);
    if (loop) {
      assert.equal(calls+1,visits,path);
      assert.equal(args[0],input,path);
      const other=converted(input);
      if (!from) assert.equal(Reflect.apply(equal,instance,[other]),true,path);
    } else assert.equal(args[0],"islamicc",path);
    const value=Reflect.apply(fn,self,args);
    calls++;
    if (from || replace) {
      check(value,civil);
      fresh(value);
      if (from) assert.equal(Reflect.apply(equal,prior,[value]),true,path);
      if (replace) {
        check(instance,"iso8601");
        const restored=Reflect.apply(fn,value,["iso8601"]);
        assert.equal(Reflect.apply(equal,instance,[restored]),true,path);
      }
      expected=civil;
    } else if (op === "equals") {
      assert.equal(value,true,path);
    } else {
      fresh(value);
      assert.equal(Object.getPrototypeOf(value),D.prototype,path);
      for (const prop of ["years","months","weeks","days","hours","minutes","seconds",
                          "milliseconds","microseconds","nanoseconds","sign"]) assert.equal(value[prop],0,path);
    }
    answer=value;
    return value;
  });

  if (reading) {
    Object.defineProperty(P,"calendarId",{...own(P,"calendarId"),get:new Proxy(get,{apply(fn,self,args) {
      assert.equal(self,answer,path);
      assert.equal(reads++,claims,path);
      return Reflect.apply(fn,self,args);
    }})});
    wrap(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(reads,claims+1,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      claims++;
      return Reflect.apply(fn,self,args);
    });
  } else {
    if (op !== "equals") {
      const blank = own(D.prototype,"blank");
      Object.defineProperty(D.prototype,"blank",{...blank,get:new Proxy(blank.get,{apply(fn,self,args) {
        assert.equal(self,answer,path);
        assert.equal(reads++,claims,path);
        return Reflect.apply(fn,self,args);
      }})});
    }
    ctx.assert = new Proxy(ctx.assert,{apply(fn,self,args) {
      assert.equal(calls,claims+1,path);
      assert.equal(args[0],true,path);
      claims++;
      return Reflect.apply(fn,self,args);
    }});
  }
  script.runInContext(ctx,{timeout:2000});
  const checks = replace ? 1 : 2;
  assert.deepEqual([made,calls,loops,visits,reads,claims],
    [ctor ? 2 : from ? 0 : 1,ctor ? 0 : checks,+loop,loop ? 2 : 0,op === "equals" ? 0 : checks,checks],path);
  if (ctor) {
    assert.equal(ctx.result,instance,path);
    assert.equal(original.result.calendarId,"ethioaa",path);
  } else if (!from) {
    const receiver = new Script("instance");
    assert.equal(receiver.runInContext(ctx,{timeout:1000}),instance,path);
    assert.equal(receiver.runInContext(original,{timeout:1000}).calendarId,replace ? "iso8601" : civil,path);
  }
}
