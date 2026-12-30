import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/calendar-mismatch\.js$/;
export function calendarMismatchSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  const calendars = [family === "ZonedDateTime" ? "iso8601" : "gregory","japanese"];
  return {family,method,calendars,profile:"temporalCalendarMismatch",features:["Temporal"]};
}

export function requireMismatchCalendars(row,ctx) {
  const {calendars} = calendarMismatchSite(row.path);
  const ids = ctx.Intl.supportedValuesOf("calendar");
  for (const id of calendars) assert.ok(ids.includes(id),row.path);
}

export function observeCalendarMismatch(row,script,ctx) {
  const {path} = row;
  const {family,method,calendars} = calendarMismatchSite(path);
  requireMismatchCalendars(row,ctx);
  const T = ctx.Temporal, ctor = T[family], proto = ctor.prototype;
  const inputs = [];
  let calls = 0, checks = 0, active = false;
  T[family] = new Proxy(ctor,{construct(fn,args,target) {
    assert.equal(active,false,path);
    const calendar = calendars[inputs.length];
    assert.equal(args[family === "PlainDate" ? 3 : 2],calendar,path);
    const value = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.equal(value.calendarId,calendar,path);
    inputs.push(value);
    return value;
  }});
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(inputs.length,2,path);
    assert.notEqual(inputs[0],inputs[1],path);
    assert.equal(ctor.compare(...inputs),0,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(calls,1,path);
    checks++;
    return result;
  });
  wrap(proto,method,(fn,self,args)=>{
    assert.equal(active,true,path);
    assert.equal(self,inputs[0],path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],inputs[1],path);
    try {
      return Reflect.apply(fn,self,args);
    } catch (error) {
      assert.equal(error?.constructor,ctx.RangeError,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.deepEqual(inputs.map(v => v.calendarId),calendars,path);
      calls++;
      throw error;
    }
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(checks,1,path);
  assert.equal(calls,1,path);
}
