import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(weekOfYear|yearOfWeek)\/non-iso-week-of-year\.js$/;
const calendars = ["buddhist","chinese","coptic","dangi","ethioaa","ethiopic","gregory","hebrew",
  "indian","islamic-civil","islamic-tbla","islamic-umalqura","japanese","persian","roc"];

export function weekFieldsSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,field] = hit;
  return {family,field,profile:"temporalWeekFields",features:["Temporal","Intl.Era-monthcode"]};
}

export function requireWeekCalendars(row,ctx) {
  const supported = ctx.Intl.supportedValuesOf("calendar");
  for (const id of calendars) assert.ok(supported.includes(id),row.path + " " + id);
}

// The original Script runs first. This realm independently checks each
// receiver, its own calendar slot and the inherited getter before sameValue.
export function observeWeekFields(row,script,ctx) {
  const {path} = row, {family,field} = weekFieldsSite(path);
  requireWeekCalendars(row,ctx);
  const temporal = ctx.Temporal, ctor = temporal[family], proto = ctor.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,field);
  const index = family === "PlainDate" ? 3 : family === "PlainDateTime" ? 9 : 2;
  const remaining = new Set(calendars), seen = new Set();
  let receiver, current, read = false;
  temporal[family] = new Proxy(ctor,{construct(fn,args,target) {
    assert.equal(receiver,undefined,path);
    assert.equal(args.length,index + 1,path);
    current = args[index];
    assert.ok(remaining.delete(current),path);
    receiver = Reflect.construct(fn,args,target);
    assert.ok(!seen.has(receiver),path);
    seen.add(receiver);
    assert.equal(Object.getPrototypeOf(receiver),proto,path);
    assert.equal(receiver.calendarId,current,path);
    assert.equal(Object.hasOwn(receiver,field),false,path);
    if (family === "ZonedDateTime") {
      assert.equal(receiver.timeZoneId,"UTC",path);
      assert.equal(receiver.epochNanoseconds,args[0],path);
    }
    return receiver;
  }});
  Object.defineProperty(proto,field,{...desc,get:new Proxy(desc.get,{apply(fn,self,args) {
    assert.equal(self,receiver,path);
    assert.equal(read,false,path);
    assert.equal(args.length,0,path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(value,undefined,path);
    read = true;
    return value;
  }})});
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.ok(receiver && read,path);
    assert.deepEqual([...args],[undefined,undefined,current + " does not provide week numbers"],path);
    const result = Reflect.apply(fn,self,args);
    read = false;
    receiver = undefined;
    return result;
  });
  script.runInContext(ctx,{timeout:1500});
  assert.equal(remaining.size,0,path);
  assert.equal(seen.size,calendars.length,path);
  assert.equal(receiver,undefined,path);
  assert.equal(read,false,path);
}
