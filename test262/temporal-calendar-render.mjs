import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { displayOrder } from "./temporal-string-precision.mjs";

const route = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/prototype\/(toJSON|toString)\/calendarname(?:-(always|auto|never|critical|undefined))?\.js$/;
const positions = {PlainDate:3,PlainDateTime:9,PlainMonthDay:2,PlainYearMonth:2,ZonedDateTime:2};

export function calendarRenderSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,method,option] = hit;
  if ((method === "toString") !== Boolean(option)) return;
  const ignored = method === "toJSON" && family === "PlainMonthDay";
  return {family,method,option,ignored,loop:ignored || method === "toString",
    profile:"temporalCalendarRender",features:["Temporal"]};
}

export function observeCalendarRender({path},script,ctx) {
  const {family,method,option,ignored,loop} = calendarRenderSite(path);
  const C = ctx.Temporal[family], proto = C.prototype, objects = new Set(), bags = new Set();
  let instance, pending, seen = 0;
  const ctor = new Proxy(C,{construct(fn,args,target) {
    assert.equal(target,ctor,path);
    assert.equal(instance,undefined,path);
    const specified = !loop || seen > 0;
    assert.equal(args.length,positions[family]+Number(specified),path);
    if (specified) assert.equal(args.at(-1),"gregory",path);
    instance = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(instance),proto,path);
    assert.equal(instance.calendarId,specified ? "gregory" : "iso8601",path);
    objects.add(instance);
    return instance;
  }});
  ctx.Temporal[family] = ctor;
  wrap(proto,method,(fn,self,args)=>{
    assert.equal(self,instance,path);
    assert.equal(pending,undefined,path);
    assert.equal(args.length,loop ? 1 : 0,path);
    if (loop) {
      const [bag] = args, reads = [];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),["calendarName"],path);
      const desc = Object.getOwnPropertyDescriptor(bag,"calendarName");
      if (ignored) assert.equal(typeof desc.get,"function",path);
      else {
        assert.ok(Object.hasOwn(desc,"value"),path);
        assert.equal(desc.value,option === "undefined" ? undefined : option,path);
      }
      bags.add(bag);
      const tracked = new Proxy(bag,{get(obj,name,receiver) {
        assert.equal(receiver,tracked,path);
        reads.push(name);
        return Reflect.get(obj,name,receiver);
      }});
      pending = Reflect.apply(fn,self,[tracked]);
      assert.deepEqual(reads,ignored ? [] : displayOrder[family],path);
    } else pending = Reflect.apply(fn,self,args);
    assert.equal(typeof pending,"string",path);
    return pending;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(typeof pending,"string",path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],pending,path);
    const result = Reflect.apply(fn,self,args);
    instance = pending = undefined;
    seen++;
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(instance,undefined,path);
  assert.equal(pending,undefined,path);
  assert.equal(seen,loop ? 2 : 1,path);
  assert.equal(objects.size,seen,path);
  assert.equal(bags.size,ignored ? 1 : loop ? 2 : 0,path);
}
