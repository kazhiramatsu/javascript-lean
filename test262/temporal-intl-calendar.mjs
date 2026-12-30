import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/intl402\/Temporal\/(Duration|PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(prototype\/)?(compare|round|total|from|withCalendar)\/calendar-intl-objects\.js$/;
export function intlCalendarSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  if (!!proto !== ["round","total","withCalendar"].includes(method)) return;
  if ((family === "Duration") !== ["compare","round","total"].includes(method)) return;
  if (method === "withCalendar" && ["PlainMonthDay","PlainYearMonth"].includes(family)) return;
  return {family,method,member:!!proto,profile:"temporalIntlCalendar",features:["Temporal","Intl.Locale"]};
}

// Independent control after the unmodified Script. Calendar conversion
// must not ask the Intl object for an ordinary or primitive conversion.
export function observeIntlCalendar(row,script,ctx) {
  const {path} = row, {family,method,member} = intlCalendarSite(path);
  const services = ["DateTimeFormat","Locale"], values = [], thrown = new Set();
  const temporal = ctx.Temporal[family], hold = member ? temporal.prototype : temporal;
  let calls = 0, assertions = 0, active = false, receiver, firstPair, unexpected = 0;
  function poison() {
    ++unexpected;
    throw new Error("unexpected read in calendar conversion");
  }
  for (const name of services) {
    const ctor = ctx.Intl[name];
    ctx.Intl[name] = new Proxy(ctor,{construct(fn,args,target) {
      assert.equal(name,services[values.length],path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.equal(args[1].calendar,"iso8601",path);
      const obj = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(obj),ctor.prototype,path);
      for (const key of [Symbol.toPrimitive,"valueOf","toString","calendar"])
        Object.defineProperty(obj,key,{get:poison,configurable:true});
      values.push(obj);
      return obj;
    }});
  }
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(args[2],"Intl." + services[assertions] + " instance is not accepted as a calendar",path);
    assert.equal(values.length,2,path);
    assert.notEqual(values[0],values[1],path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(calls,++assertions,path);
    return result;
  });
  wrap(hold,method,(fn,self,args)=>{
    assert.ok(active,path);
    assert.equal(args.length,method === "compare" ? 3 : 1,path);
    if (member) {
      assert.equal(Object.getPrototypeOf(self),hold,path);
      if (calls === 0) receiver = self;
      assert.equal(self,receiver,path);
    } else assert.equal(self,temporal,path);
    const log = [];
    function watch(obj,key) {
      const prop = Object.getOwnPropertyDescriptor(obj,key);
      assert.ok(prop?.enumerable && prop.writable && prop.configurable,path);
      Object.defineProperty(obj,key,{get() { log.push(key); return prop.value; },configurable:true});
      return prop.value;
    }
    const expected = [];
    if (method === "withCalendar") assert.equal(args[0],values[calls],path);
    else {
      let bag = args[0];
      if (family === "Duration") {
        const opts = args.at(-1);
        if (method === "compare") {
          if (calls === 0) firstPair = args.slice(0,2);
          assert.notEqual(args[0],args[1],path);
          for (const i of [0,1]) {
            assert.equal(Object.getPrototypeOf(args[i]),temporal.prototype,path);
            assert.equal(args[i],firstPair[i],path);
          }
        } else {
          const unit = method === "round" ? "smallestUnit" : "unit";
          assert.equal(opts[unit],"months",path);
          Object.defineProperty(opts,unit,{get:poison});
          if (method === "round") {
            assert.equal("largestUnit" in opts,false,path);
            Object.defineProperty(opts,"largestUnit",{get() { log.push("largestUnit"); }});
            expected.push("largestUnit");
          }
        }
        bag = watch(opts,"relativeTo");
        expected.push("relativeTo");
      }
      assert.equal(watch(bag,"calendar"),values[calls],path);
      expected.push("calendar");
      for (const key of Object.keys(bag)) if (key !== "calendar")
        Object.defineProperty(bag,key,{get:poison});
    }
    try {
      return Reflect.apply(fn,self,args);
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
      assert.equal(e.constructor,ctx.TypeError,path);
      assert.deepEqual(log,expected,path);
      thrown.add(e);
      ++calls;
      throw e;
    }
  });
  script.runInContext(ctx,{timeout:1800});
  assert.equal(unexpected,0,path);
  assert.equal(assertions,services.length,path);
  assert.equal(thrown.size,services.length,path);
}
