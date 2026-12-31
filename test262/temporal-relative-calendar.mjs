import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const selector = /^test\/built-ins\/Temporal\/Duration\/prototype\/(round|total)\/relativeto-propertybag-calendar-wrong-type\.js$/;

export function relativeCalendarSite(path) {
  const hit = selector.exec(path);
  if (hit) return {method:hit[1],features:["BigInt","Symbol","Temporal"],profile:"temporalRelativeCalendar"};
}

const environment = new Script(
  "({D:Temporal.Duration,P:Temporal.PlainDate,Z:Temporal.ZonedDateTime,H:assert,E:TypeError,R:RangeError,O:Object.prototype})");

export function relativeEnvironment(ctx) {
  const env = environment.runInContext(ctx,{timeout:1000});
  for (const C of [env.P,env.Z]) {
    assert.equal(Object.getPrototypeOf(C.prototype),env.O);
    assert.throws(()=>C.prototype.day,e=>Object.getPrototypeOf(e) === env.E.prototype);
  }
  assert.notEqual(env.P,env.Z);
  assert.notEqual(env.P.prototype,env.Z.prototype);
  return env;
}

export function checkRelativeSample(v,index,{P,Z,O},path) {
  if (index === 0) {
    assert.equal(typeof v,"symbol",path);
    assert.equal(v.description,undefined,path);
    assert.equal(Symbol.keyFor(v),undefined,path);
  } else if (index === 1) {
    assert.equal(Object.getPrototypeOf(v),O,path);
    assert.deepEqual(Reflect.ownKeys(v),[],path);
  } else {
    assert.ok(index < 6,path);
    assert.equal(v,[P,P.prototype,Z,Z.prototype][index-2],path);
  }
}

// Reading the outer option and the nested calendar must stop before
// any other property. Leave the calendar value itself untouched, including
// when it is a constructor or a prototype with a throwing day getter.
export function observeRelativeCalendar({path},script,ctx) {
  const {method} = relativeCalendarSite(path);
  const realm = relativeEnvironment(ctx), {D,H,E,O} = realm;
  const round = method === "round", key = round ? "largestUnit" : "unit";
  const primitives = [null,true,1,1n,19970327,-19970327,1234567890];
  const errors = new Set(), records = new Set();
  let inside = false, index = 0, caught, first;
  function fresh(record,keys) {
    assert.equal(Object.getPrototypeOf(record),O,path);
    assert.ok(!records.has(record),path);
    records.add(record);
    assert.deepEqual(Reflect.ownKeys(record),keys,path);
    for (const k of keys) {
      const d = Object.getOwnPropertyDescriptor(record,k);
      assert.ok(d.enumerable && d.writable && d.configurable,path);
    }
  }
  wrap(D.prototype,method,(fn,self,args)=>{
    assert.ok(inside && !caught && index < primitives.length+6,path);
    if (index === 0) first = self;
    assert.equal(first,self,path);
    assert.equal(Object.getPrototypeOf(self),D.prototype,path);
    assert.equal(self.toString(),"P1YT24H",path);
    assert.equal(args.length,1,path);
    const options = args[0], seen = [];
    fresh(options,[key,"relativeTo"]);
    assert.equal(options[key],round ? "years" : "days",path);
    const relative = options.relativeTo;
    fresh(relative,["year","monthCode","day","calendar"]);
    assert.deepEqual([relative.year,relative.monthCode,relative.day],[2019,"M11",1],path);
    if (index < primitives.length) assert.equal(relative.calendar,primitives[index],path);
    else checkRelativeSample(relative.calendar,index-primitives.length,realm,path);
    const inner = new Proxy(relative,{get(target,k,receiver) {
      seen.push("inner."+String(k));
      return Reflect.get(target,k,receiver);
    }});
    const outer = new Proxy(options,{get(target,k,receiver) {
      seen.push(k);
      return k === "relativeTo" ? inner : Reflect.get(target,k,receiver);
    }});
    try { Reflect.apply(fn,self,[outer]); }
    catch (e) {
      assert.deepEqual(seen,[...(round ? [key] : []),"relativeTo","inner.calendar"],path);
      assert.equal(Object.getPrototypeOf(e),E.prototype,path);
      assert.equal(e.constructor,E,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      caught = e;
      index++;
      throw e;
    }
    assert.fail(path+" accepted an invalid calendar");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args[0],E,path);
    assert.ok(!inside && typeof args[1] === "function",path);
    assert.ok(args[2].endsWith(" is not a valid calendar"),path);
    inside = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    inside = false;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,primitives.length+6,path);
  assert.equal(errors.size,index,path);
  assert.equal(records.size,2*index,path);
}
