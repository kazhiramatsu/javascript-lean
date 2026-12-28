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

const formats = new Set(["string","string-datetime","string-year-zero","string-sub-minute-offset",
  "string-leap-second"]);
export function validateZone({path,features}) {
  assert.ok(path.startsWith(root) && path.endsWith(".js"),path);
  const parts = path.slice(root.length,-3).split("/timezone-");
  const [key,name] = parts;
  assert.ok(parts.length === 2 && Object.hasOwn(kinds,key) && key !== "instant",path);
  assert.ok(formats.has(name) || (key === "zonedDateTimeISO" &&
    ["case-insensitive","string-multiple-offsets"].includes(name)),path);
  assert.deepEqual(features,name === "string-year-zero" ? ["Temporal","arrow-function"] : ["Temporal"],path);
  return [key,name];
}

// The native observer independently checks the two recorded outcomes
// (fresh allocation or fresh RangeError) without inspecting wall time.
function expectedZones(key,name) {
  const zoned = key === "zonedDateTimeISO";
  switch (name) {
    case "case-insensitive": return ["UTC"];
    case "string-multiple-offsets": return ["+01:46"];
    case "string-sub-minute-offset": return Array(10).fill(null);
    case "string-year-zero": return [null,null];
    case "string-leap-second": return [zoned ? "UTC" : true,null];
    case "string": return zoned ? ["UTC","+01:30"] : [true,true];
    case "string-datetime": return [
      ...Array(21).fill(null),
      ...(zoned ? ["UTC","-07:00","UTC","UTC","UTC"] : Array(14).fill(true)),
    ];
    default: throw Error(name);
  }
}

export function observeZone(row,script,original,ctx) {
  const {path} = row, [key,name] = validateZone(row);
  const T = read.runInContext(ctx,timeout), now = T.Now;
  assert.notEqual(read.runInContext(original,timeout).Now,now,path);
  const results = new Set(), ids = [], allocated = [];
  const expected = expectedZones(key,name);
  for (const method of Object.keys(kinds)) {
    now[method] = new Proxy(now[method],{apply(fn,self,args) {
      assert.equal(self,now,path);
      assert.equal(method,key,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      const wanted = expected[ids.length];
      assert.notEqual(wanted,undefined,path);
      let value;
      try {
        value = Reflect.apply(fn,self,args);
      } catch (e) {
        assert.equal(wanted,null,path);
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.equal(Object.hasOwn(e,"constructor"),false,path);
        assert.ok(!results.has(e),path);
        results.add(e);
        ids.push(null);
        throw e;
      }
      assert.notEqual(wanted,null,path);
      assert.ok(!results.has(value),path);
      results.add(value);
      assert.equal(Object.getPrototypeOf(value),T[kinds[key]].prototype,path);
      assert.deepEqual(Reflect.ownKeys(value),[],path);
      ids.push(key === "zonedDateTimeISO" ? value.timeZoneId : true);
      allocated.push(value);
      return value;
    }});
  }
  script.runInContext(ctx,timeout);
  assert.deepEqual(ids,expected,path);
  assert.equal(results.size,expected.length,path);
  // Read back slots after all later allocations.
  if (key === "zonedDateTimeISO")
    assert.deepEqual(allocated.map(x => x.timeZoneId),expected.filter(x => x !== null),path);
}
