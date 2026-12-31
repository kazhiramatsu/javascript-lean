import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { calendarFields } from "./temporal-factory-defaults.mjs";

const test = /^test\/built-ins\/Temporal\/(ZonedDateTime|PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth)\/from\/negative-month(-or-day)?\.js$/;

export function earlyFieldsSite(path) {
  const hit = test.exec(path);
  if (!hit || Boolean(hit[2]) === (hit[1] === "PlainYearMonth")) return;
  return {family:hit[1],profile:"temporalEarlyFields",features:["Temporal"]};
}

const intrinsics = new Script("({T:Temporal,H:assert,R:RangeError,O:Object.prototype})");

// In a fresh realm substitute only a logging proxy at the factory boundary.
// Predict the stopping key from the input descriptors, independently of
// the thrown value and without consulting any later getters.
export function observeEarlyFields({path},script,ctx) {
  const {family} = earlyFieldsSite(path);
  const {T,H,R,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const C = T[family], fields = calendarFields(family);
  const samples = new Set(), errors = new Set(), stops = [];
  let inside = false, caught;
  wrap(C,"from",(fn,self,args)=>{
    assert.ok(inside && !caught,path);
    assert.equal(self,C,path);
    assert.equal(args.length,1,path);
    const bag = args[0];
    assert.equal(Object.getPrototypeOf(bag),O,path);
    assert.ok(!samples.has(bag),path);
    samples.add(bag);
    const expected = fields.findIndex(k=>{
      if (k !== "month" && k !== "day") return false;
      const value = Object.getOwnPropertyDescriptor(bag,k)?.value;
      return Number.isInteger(value) && value <= 0;
    });
    assert.ok(expected >= 0,path);
    const reads = [];
    const proxy = new Proxy(bag,{get(target,k,receiver) {
      reads.push(k);
      return Reflect.get(target,k,receiver);
    }});
    try { Reflect.apply(fn,self,[proxy]); }
    catch (e) {
      assert.deepEqual(reads,fields.slice(0,expected+1),path);
      assert.equal(Object.getPrototypeOf(e),R.prototype,path);
      assert.equal(e.constructor,R,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      stops.push(fields[expected]);
      caught = e;
      throw e;
    }
    assert.fail(path+" returned a date");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args[0],R,path);
    assert.ok(!inside && typeof args[1] === "function",path);
    inside = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    inside = false;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual(stops,family === "PlainYearMonth" ? ["month"] : ["month","day"],path);
  assert.equal(samples.size,stops.length,path);
  assert.equal(errors.size,stops.length,path);
}
