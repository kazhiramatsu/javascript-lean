import assert from "node:assert/strict";
import { monitorBags, expectedReads } from "./temporal-bag-events.mjs";
import { fieldOrder } from "./temporal-field-events.mjs";

const request = /^test\/built-ins\/Temporal\/(\w+)\/prototype\/(\w+)\/order-of-operations\.js$/;
const outputs = new Map([
  ["PlainDate.toPlainDateTime","PlainDateTime"],
  ["PlainDate.toZonedDateTime","ZonedDateTime"],
  ["PlainDateTime.toZonedDateTime","ZonedDateTime"],
  ["PlainDateTime.withPlainTime","PlainDateTime"],
  ["PlainMonthDay.toPlainDate","PlainDate"],
  ["PlainYearMonth.toPlainDate","PlainDate"],
  ["ZonedDateTime.withPlainTime","ZonedDateTime"],
]);
export function composeEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  const output = outputs.get(hit[1] + "." + hit[2]);
  if (output) return {family:hit[1],method:hit[2],output,features:["Temporal"],profile:"temporalComposeEvents"};
}

export function observeComposeEvents(row,script,ctx) {
  const {path} = row, {family,method,output} = composeEventsSite(path);
  const monitor = monitorBags(ctx,path);
  const {T,bags,events,comparisons} = monitor;
  const proto = T[family].prototype;
  const nested = family === "PlainDate" && method === "toZonedDateTime";
  const utc = family === "PlainDateTime" && method === "toZonedDateTime";
  const date = method === "toPlainDate";
  const keys = date ? [family === "PlainMonthDay" ? "year" : "day"] :
    utc ? ["disambiguation"] : fieldOrder("PlainTime",false);
  let calls = 0;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      assert.equal(events.length,0,path);
      assert.equal(monitor.log.length,0,path);
      assert.equal(bags.length,nested ? 2 : 1,path);
      const [inner,outer] = bags;
      assert.equal(args.length,utc ? 2 : 1,path);
      if (utc) assert.equal(args[0],"UTC",path);
      assert.equal(args.at(-1),nested ? outer.proxy : inner.proxy,path);
      const expected = [];
      if (nested) {
        assert.equal(outer.raw.plainTime,inner.proxy,path);
        assert.equal(outer.raw.timeZone,"UTC",path);
        expected.push(...expectedReads(outer,["timeZone","plainTime"],"toString"));
      }
      expected.push(...expectedReads(inner,keys,utc ? "toString" : "valueOf"));
      const result = Reflect.apply(fn,self,args);
      assert.deepEqual(events,expected,path);
      assert.equal(Object.getPrototypeOf(result),T[output].prototype,path);
      assert.notEqual(result,self,path);
      if (!utc) {
        for (const k of keys) assert.equal(result[k],Math.trunc(inner.raw[k]),path);
      }
      if (output === "ZonedDateTime") assert.equal(result.timeZoneId,"UTC",path);
      if (utc) assert.ok(result.toPlainDateTime().equals(self),path);
      if (date) assert.equal(result.monthCode,self.monthCode,path);
      else if (!utc) assert.ok(result.toPlainDate().equals(family === "PlainDate" ? self : self.toPlainDate()),path);
      return result;
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls,1,path);
  assert.equal(comparisons.length,1,path);
  assert.equal(events.length,0,path);
}
