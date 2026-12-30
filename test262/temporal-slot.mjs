import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(prototype\/)?(from|compare|equals|since|until|round|total)\/calendar-temporal-object\.js$/;
const fixtures = ["PlainDate","PlainDateTime","PlainMonthDay","PlainYearMonth","ZonedDateTime"];

export function slotSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  return { family,method,proto:!!proto,profile:"temporalSlot",features:["Temporal"] };
}

// The original helper creates five real objects, each with two own
// accessor traps. Observe the actual callback invocations in a fresh realm.
// A property read must land on the bag, never on the calendar value.
export function observeSlot({path},script,ctx) {
  const {family,method,proto} = slotSite(path);
  const helper = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const T = ctx.Temporal, ctor = T[family];
  const seen = new Set(), ids = new Set(), fields = pluralUnits("PlainDateTime");
  let active, count = 0, calls = 0, gets = 0, previous;
  function fresh(obj,base) {
    assert.equal(Object.getPrototypeOf(obj),base,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  wrap(helper,"checkToTemporalCalendarFastPath",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(args.length,1,path);
    assert.equal(count,0,path);
    const fn = new Proxy(args[0],{apply(cb,receiver,values) {
      assert.equal(values.length,1,path);
      assert.equal(active,undefined,path);
      active = values[0];
      fresh(active,T[fixtures[count]].prototype);
      for (const key of ["calendar","calendarId"]) {
        const d = Object.getOwnPropertyDescriptor(active,key);
        assert.equal(typeof d?.get,"function",path);
        assert.deepEqual([d.set,d.enumerable,d.configurable],[undefined,false,false],path);
        assert.ok(!ids.has(d.get),path);
        ids.add(d.get);
      }
      assert.equal(Reflect.apply(cb,receiver,values),undefined,path);
      active = undefined;
      assert.equal(calls,++count,path);
    }});
    return Reflect.apply(target,self,[fn]);
  });
  function bag(obj) {
    fresh(obj,ctx.Object.prototype);
    assert.equal(Object.getOwnPropertyDescriptor(obj,"calendar")?.value,active,path);
    return new Proxy(obj,{get(o,k,r) {
      if (k === "calendar") gets++;
      return Reflect.get(o,k,r);
    }});
  }
  wrap(proto ? ctor.prototype : ctor,method,(target,self,args)=>{
    assert.ok(active,path);
    assert.equal(calls,count,path);
    if (proto) fresh(self,ctor.prototype);
    else assert.equal(self,ctor,path);
    const start = gets;
    if (family === "Duration") {
      const options = args.at(-1);
      fresh(options,ctx.Object.prototype);
      if (!proto) for (const arg of args.slice(0,-1)) fresh(arg,ctor.prototype);
      const value = bag(options.relativeTo);
      args[args.length-1] = new Proxy(options,{get(o,k,r) {
        return k === "relativeTo" ? value : Reflect.get(o,k,r);
      }});
    } else {
      assert.equal(args.length,method === "compare" ? 2 : 1,path);
      for (let i = 0; i < args.length; i++) args[i] = bag(args[i]);
    }
    const result = Reflect.apply(target,self,args);
    assert.equal(gets-start,method === "compare" && family !== "Duration" ? 2 : 1,path);
    let observed;
    if (method === "from") {
      fresh(result,ctor.prototype);
      observed = result.calendarId;
      assert.equal(observed,"iso8601",path);
    } else if (method === "compare") {
      assert.equal(result,family === "Duration" ? 0 : -1,path);
      observed = result;
    } else if (method === "equals") {
      assert.equal(result,false,path);
      observed = result;
    } else if (method === "total") {
      assert.ok(Number.isSafeInteger(result) && result > 0,path);
      observed = result;
    } else {
      fresh(result,T.Duration.prototype);
      assert.equal(result.sign,method === "since" ? -1 : 1,path);
      observed = fields.map(name=>result[name]);
    }
    if (calls++) assert.deepEqual(observed,previous,path);
    previous = observed;
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,fixtures.length,path);
  assert.equal(ids.size,fixtures.length*2,path);
}
