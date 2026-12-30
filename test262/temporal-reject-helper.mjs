import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/built-ins\/Temporal\/(PlainMonthDay|PlainYearMonth)\/(prototype\/)?(equals|since|until|from|compare)\/argument-string-invalid\.js$/;
export function rejectHelperSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  if (!!proto !== ["equals","since","until"].includes(method)) return;
  if (family === "PlainMonthDay" && method !== "equals") return;
  return {profile:"temporalRejectHelper",family,method,features:["Temporal"]};
}

export function rejectHelperTable(md) {
  const source = readFileSync(new URL("../lean/Test262TemporalRejectHelperSource.lean",import.meta.url),"utf8");
  const data = (md ? /^def monthDayData : List String := (.*)$/m : /^def yearMonthData : List String := (.*)$/m).exec(source);
  assert.ok(data);
  return JSON.parse(data[1]);
}

export function observeRejectHelper({path},script,ctx) {
  const { family,method } = rejectHelperSite(path);
  const md = family === "PlainMonthDay", factory = method === "from", pair = method === "compare";
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const helpers = ctx.TemporalHelpers.ISO, expected = rejectHelperTable(md);
  let fixture, source, count = 0;
  const errors = new Set(), bags = new Set();
  wrap(helpers,md ? "plainMonthDayStringsInvalid" : "plainYearMonthStringsInvalid",(fn,self,args)=>{
    assert.equal(self,helpers,path);
    assert.equal(source,undefined,path);
    assert.equal(args.length,0,path);
    source = Reflect.apply(fn,self,args);
    assert.ok(Array.isArray(source),path);
    assert.deepEqual(Array.from(source),expected,path);
    return source;
  });
  wrap(factory || pair ? ctor : proto,method,(fn,self,args)=>{
    assert.ok(source,path);
    const index = pair || factory ? Math.floor(count/2) : count;
    const input = pair ? count%2 : 0;
    assert.equal(args.length,pair || factory ? 2 : 1,path);
    assert.equal(args[input],expected[index],path);
    if (pair || factory) assert.equal(self,ctor,path);
    const reads = [];
    if (factory) {
      const bag = args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),["overflow"],path);
      assert.equal(bag.overflow,count%2 ? "constrain" : "reject",path);
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      args[1] = new Proxy(bag,{get(obj,k,receiver) {
        reads.push(k);
        return Reflect.get(obj,k,receiver);
      }});
    } else {
      const other = pair ? args[1-input] : self;
      assert.equal(Object.getPrototypeOf(other),proto,path);
      fixture ??= other;
      assert.equal(other,fixture,path);
    }
    try { Reflect.apply(fn,self,args); }
    catch (err) {
      assert.equal(Object.getPrototypeOf(err),ctx.RangeError.prototype,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      assert.deepEqual(reads,factory && /^[+-]999999-01$/.test(expected[index]) ? ["overflow"] : [],path);
      count++;
      throw err;
    }
    assert.fail("expected RangeError in "+path);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,expected.length * (factory || pair ? 2 : 1),path);
  assert.deepEqual(Array.from(source),expected,path);
}
