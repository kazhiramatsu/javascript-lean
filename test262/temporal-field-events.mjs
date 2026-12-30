// A second, instrumented realm checks the mandatory field prefix,
// the options-only suffix on clones and strings, and the null retry.
import assert from "node:assert/strict";
import { monitorBags, expectedReads } from "./temporal-bag-events.mjs";

const request = /^test\/built-ins\/Temporal\/(PlainDate|PlainTime|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(from|prototype\/with)\/order-of-operations\.js$/;
export function fieldEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  return {family:hit[1],update:hit[2] !== "from",features:["Temporal"],profile:"temporalFieldEvents"};
}

const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];

export function fieldOrder(family,update) {
  const keys = [];
  if (family !== "PlainTime") {
    keys.push("month","monthCode","year");
    if (family !== "PlainYearMonth") keys.push("day");
  }
  if (["PlainDateTime","PlainTime","ZonedDateTime"].includes(family)) keys.push(...time);
  if (family === "ZonedDateTime") {
    keys.push("offset");
    if (!update) keys.push("timeZone");
  }
  const start = update ? ["calendar","timeZone"] : family === "PlainTime" ? [] : ["calendar"];
  return start.concat(keys.sort());
}

export const fieldHint = k => ["monthCode","offset"].includes(k) ? "toString" : "valueOf";

export function observeFieldEvents(row,script,ctx) {
  const {path} = row, {family,update} = fieldEventsSite(path);
  const monitor = monitorBags(ctx,path);
  const {T,H,A,Type,bags,events,comparisons} = monitor;
  const ctor = T[family], proto = ctor.prototype;
  const [owner,key] = update ? [proto,"with"] : [ctor,"from"];
  const extra = update ? [] : [family];
  if (!update && ["PlainDate","PlainTime","PlainDateTime"].includes(family)) {
    extra.push(family === "PlainDateTime" ? "PlainDate" : "PlainDateTime","ZonedDateTime");
  }
  if (!update) extra.push("string");
  const options = family === "ZonedDateTime" ? ["disambiguation","offset","overflow"] : ["overflow"];
  const results = new Set(), observed = [];
  let receiver, installed, log, failure, caught = false, calls = 0;
  H.observeProperty = new Proxy(H.observeProperty,{
    apply(fn,self,args) {
      const [actual,target,k,value,label] = args;
      assert.ok(update && family === "PlainDateTime",path);
      installed ??= target;
      log ??= actual;
      assert.equal(installed,target,path);
      assert.equal(log,actual,path);
      assert.equal(label,"this",path);
      assert.equal(k,time[observed.length],path);
      assert.equal(target[k],value,path);
      const result = Reflect.apply(fn,self,args);
      const desc = Object.getOwnPropertyDescriptor(target,k);
      assert.equal(typeof desc.get,"function",path);
      assert.equal(typeof desc.set,"function",path);
      observed.push(k);
      return result;
    },
  });
  owner[key] = new Proxy(owner[key],{
    apply(fn,self,args) {
      assert.equal(comparisons.length,calls,path);
      assert.equal(events.length,0,path);
      assert.equal(monitor.log.length,0,path);
      assert.equal(bags.length,2,path);
      assert.equal(args.length,2,path);
      if (update) {
        receiver ??= self;
        assert.equal(self,receiver,path);
        assert.equal(Object.getPrototypeOf(receiver),proto,path);
        if (installed) {
          assert.equal(installed,self,path);
          assert.equal(log,monitor.log,path);
        }
      } else assert.equal(self,ctor,path);

      const index = calls++;
      const reads = expectedReads(bags[0],fieldOrder(family,update),fieldHint);
      const suffix = expectedReads(bags[1],options,"toString");
      if (index === extra.length + 1) {
        assert.equal(args[0],bags[0].proxy,path);
        assert.equal(args[1],null,path);
        try {
          return Reflect.apply(fn,self,args);
        } catch (e) {
          assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
          assert.deepEqual(events,reads,path);
          failure = e;
          throw e;
        }
      }

      assert.equal(args[1],bags[1].proxy,path);
      if (!index) assert.equal(args[0],bags[0].proxy,path);
      else if (extra[index-1] === "string") assert.equal(typeof args[0],"string",path);
      else assert.equal(Object.getPrototypeOf(args[0]),T[extra[index-1]].prototype,path);
      const output = Reflect.apply(fn,self,args);
      assert.deepEqual(events,index ? suffix : reads.concat(suffix),path);
      assert.equal(Object.getPrototypeOf(output),proto,path);
      assert.notEqual(output,self,path);
      assert.notEqual(output,args[0],path);
      assert.ok(!results.has(output),path);
      results.add(output);
      if (!index) {
        for (const k of fieldOrder(family,update)) {
          if (["calendar","timeZone"].includes(k)) continue;
          if (family === "PlainMonthDay" && (k === "month" || k === "year")) continue;
          const v = bags[0].raw[k];
          assert.equal(output[k],typeof v === "number" ? Math.trunc(v) : v,path);
        }
      }
      return output;
    },
  });
  A.throws = new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.ok(!caught && !failure,path);
      assert.equal(args[0],Type,path);
      const out = Reflect.apply(fn,self,args);
      assert.ok(failure,path);
      caught = true;
      return out;
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.ok(caught,path);
  assert.deepEqual(observed,update && family === "PlainDateTime" ? time : [],path);
  assert.equal(calls,extra.length+2,path);
  assert.equal(results.size,calls-1,path);
  assert.equal(comparisons.length,calls,path);
  assert.equal(events.length,0,path);
  assert.equal(monitor.log.length,0,path);
}
