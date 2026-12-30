import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth)\/prototype\/(add|subtract)\/([a-z-]+)\.js$/;
export function monthOverflowSite(path) {
  const match = shape.exec(path);
  if (!match) return;
  const [,family,method,name] = match;
  const blank = name === "throws-if-year-outside-valid-iso-range";
  if (blank ? family !== "PlainYearMonth" : name !== (method === "add"
      ? "overflow-adding-months-to-max-year" : "overflow-subtracting-months-from-min-year")) return;
  return {family,method,blank,profile:"temporalMonthOverflow",features:["Temporal"]};
}

const globals = new Script("({T:Temporal,H:assert,R:RangeError})");

// Track identities through both failures. The argument to the second
// call is made by negated(), before subtract applies its own sign.
export function observeMonthOverflow({path},script,ctx) {
  const {family,method,blank} = monthOverflowSite(path);
  const {T,H,R} = globals.runInContext(ctx,{timeout:1000});
  const dates = [], caught = new Set(), operands = [];
  let index = 0, active = false;
  const fields = ["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
  const inspect = (d,n) => assert.deepEqual(fields.map(k=>d[k]),[0,n,n,0,0,0,0,0,0,0],path);
  for (const name of [family,"Duration"]) {
    const base = T[name];
    T[name] = new Proxy(base,{construct(fn,args,target) {
      assert.equal(target,T[name],path);
      assert.ok(!active,path);
      const value = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(value),base.prototype,path);
      if (name === "Duration") {
        assert.equal(dates.length,1,path);
        assert.equal(operands.length,0,path);
        inspect(value,blank ? 0 : 5432);
        operands.push(value);
      } else {
        assert.equal(dates.length,index,path);
        assert.equal(value.calendarId,"iso8601",path);
        assert.ok(!dates.includes(value),path);
        dates.push(value);
      }
      return value;
    }});
  }
  wrap(T.Duration.prototype,"negated",(fn,self,args)=>{
    assert.ok(active && !blank && index === 1,path);
    assert.equal(args.length,0,path);
    assert.equal(self,operands[0],path);
    const out = Reflect.apply(fn,self,args);
    assert.notEqual(out,self,path);
    assert.equal(Object.getPrototypeOf(out),T.Duration.prototype,path);
    inspect(out,-5432);
    inspect(self,5432);
    operands.push(out);
    return out;
  });
  wrap(T[family].prototype,method,(fn,self,args)=>{
    assert.ok(active && caught.size === index,path);
    assert.equal(self,dates[index],path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],operands[index],path);
    inspect(args[0],blank ? 0 : index ? -5432 : 5432);
    try {
      Reflect.apply(fn,self,args);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),R.prototype,path);
      assert.ok(!caught.has(err),path);
      caught.add(err);
      throw err;
    }
    assert.fail(path);
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args[0],R,path);
    assert.equal(args.length,2,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(caught.size,++index,path);
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([dates.length,operands.length,index,caught.size],Array(4).fill(blank ? 1 : 2),path);
  inspect(operands[0],blank ? 0 : 5432);
}
