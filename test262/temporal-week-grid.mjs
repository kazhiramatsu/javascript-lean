import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const observations = new Map([
  ["PlainDate/dayOfWeek",[7,7]],
  ["PlainDate/dayOfYear",[21,7]],
  ["PlainDate/weekOfYear",[28,28]],
  ["PlainDate/yearOfWeek",[28,28]],
  ["PlainDateTime/weekOfYear",[29,28]],
  ["PlainDateTime/yearOfWeek",[1,0]],
  ["ZonedDateTime/dayOfYear",[13,0,13]],
  ["ZonedDateTime/daysInYear",[13,0,11]],
  ["ZonedDateTime/inLeapYear",[13,0,11]],
  ["ZonedDateTime/weekOfYear",[29,28,29]],
  ["ZonedDateTime/yearOfWeek",[5,0]],
]);

export function weekGridSite(path) {
  const hit = /^test\/built-ins\/Temporal\/(\w+)\/prototype\/(\w+)\/basic\.js$/.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  const plan = observations.get(family+"/"+method);
  if (plan) return {family,method,plan,features:["Temporal"],profile:"temporalWeekGrid"};
}

const globals = new Script("({T:Temporal,H:assert})");

// Use a fresh context. An unmodified execution has already completed.
// All comparisons must follow a getter call, including the loop endpoints.
export function observeWeekGrid({path},script,ctx) {
  const {family,method,plan:[count,templates,conversions=0]} = weekGridSite(path);
  const {T,H} = globals.runInContext(ctx,{timeout:1000});
  const proto = T[family].prototype;
  const d = Object.getOwnPropertyDescriptor(proto,method);
  assert.equal(typeof d.get,"function",path);
  assert.equal(d.set,undefined,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
  let pending, last, actual, rendering;
  const seen = new Set();
  let n = 0, messages = 0, converted = 0;
  if (conversions) wrap(T.PlainDateTime.prototype,"toZonedDateTime",(fn,self,args)=>{
    assert.ok(!pending && !last,path);
    assert.deepEqual(Array.from(args),["UTC"],path);
    assert.equal(Object.getPrototypeOf(self),T.PlainDateTime.prototype,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result.timeZoneId,"UTC",path);
    assert.equal(result.calendarId,"iso8601",path);
    converted++;
    return last = result;
  });
  Object.defineProperty(proto,method,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
    assert.ok(!pending && !seen.has(self),path);
    if (last) assert.equal(self,last,path);
    last = undefined;
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(Object.hasOwn(self,method),false,path);
    assert.equal(args.length,0,path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(typeof value,method === "inLeapYear" ? "boolean" : "number",path);
    pending = self;
    seen.add(self);
    return actual = value;
  }})});
  if (templates) wrap(proto,"toString",(fn,self,args)=>{
    assert.equal(self,pending,path);
    assert.equal(args.length,0,path);
    assert.equal(rendering,undefined,path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(typeof value,"string",path);
    messages++;
    return rendering = value;
  });
  wrap(H,"sameValue",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.ok(pending,path);
    assert.equal(args[0],actual,path);
    assert.equal(args[1],actual,path);
    if (rendering !== undefined) {
      const part = method.startsWith("day") ? "on day" :
        method === "yearOfWeek" ? "in yearOfWeek" : "in week";
      assert.equal(args[2],rendering+" should be "+part+" "+actual,path);
    }
    n++;
    pending = rendering = undefined;
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:2000});
  assert.deepEqual([seen.size,n,messages,converted,pending,last],
    [count,count,templates,conversions,undefined,undefined],path);
}
