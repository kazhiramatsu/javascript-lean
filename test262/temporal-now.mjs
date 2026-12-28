import assert from "node:assert/strict";
import { Script } from "node:vm";

const root = "test/built-ins/Temporal/Now/";
const kinds = {
  instant:"Instant", plainDateISO:"PlainDate", plainTimeISO:"PlainTime",
  plainDateTimeISO:"PlainDateTime", zonedDateTimeISO:"ZonedDateTime",
};

const plans = new Map([
  ["instant",["extensible","return-value-distinct","return-value-instance","return-value-prototype"]],
  ["plainDateISO",["return-value"]],
  ["plainTimeISO",["return-value"]],
  ["plainDateTimeISO",["extensible","return-value-calendar","time-zone-undefined"]],
  ["zonedDateTimeISO",["extensible","return-value","time-zone-undefined"]],
  ["timeZoneId",["extensible","return-value"]],
  ["toStringTag",["string"]],
]);

export function validateNow({path,features}) {
  assert.ok(path.startsWith(root) && path.endsWith(".js"),path);
  const parts = path.slice(root.length,-3).split("/");
  const [key,name] = parts;
  assert.ok(parts.length === 2 && plans.get(key)?.includes(name),path);
  assert.deepEqual(features,key === "toStringTag" ? ["Symbol.toStringTag","Temporal"] : ["Temporal"],path);
  return [key,name];
}

const read = new Script("Temporal");
const timeout = {timeout:1000};

// No comparisons between wall-clock readings. Even with a frozen clock
// the identities must differ, and UTC is a property of the runner.
export function observeNow(row,script,original,ctx) {
  const {path} = row;
  const [key,name] = validateNow(row);
  const other = read.runInContext(original,timeout).Now;
  const T = read.runInContext(ctx,timeout), now = T.Now;
  assert.notEqual(now,other,path);
  assert.equal(now.timeZoneId(),"UTC",path);
  if (name === "extensible") {
    assert.ok(Object.isExtensible(other[key]) && Object.isExtensible(now[key]),path);
    assert.notEqual(now[key],other[key],path);
  }
  if (name === "string") assert.equal(String(now),"[object Temporal.Now]",path);
  const calls = [], objects = new Set();
  for (const method of [...Object.keys(kinds),"timeZoneId"]) {
    now[method] = new Proxy(now[method],{apply(fn,self,args) {
      assert.equal(self,now,path);
      calls.push([method,...args]);
      const value = Reflect.apply(fn,self,args);
      if (method === "timeZoneId") {
        assert.equal(value,"UTC",path);
        return value;
      }
      const ctor = T[kinds[method]];
      assert.equal(Object.getPrototypeOf(value),ctor.prototype,path);
      assert.ok(value instanceof ctor && !objects.has(value),path);
      objects.add(value);
      assert.deepEqual(Reflect.ownKeys(value),[],path);
      if (method === "instant" || method === "zonedDateTimeISO") {
        const ns = value.epochNanoseconds;
        assert.equal(typeof ns,"bigint",path);
        assert.ok(ns >= -8640000000000000000000n && ns <= 8640000000000000000000n,path);
      }
      if (method === "zonedDateTimeISO") assert.equal(value.timeZoneId,"UTC",path);
      if (!["instant","plainTimeISO"].includes(method)) assert.equal(value.calendarId,"iso8601",path);
      return value;
    }});
  }
  script.runInContext(ctx,timeout);
  const zoned = key === "zonedDateTimeISO";
  const expected = name === "string" || name === "extensible" ? [] :
    name === "return-value-distinct" ? [[key],[key]] :
    name === "time-zone-undefined" ? [...(zoned ? [["timeZoneId"]] : []),[key,undefined],[key]] :
    zoned ? [[key],["timeZoneId"]] : [[key]];
  assert.deepEqual(calls,expected,path);
}
