import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { zoneIdentifier, offsetNS } from "./temporal-transfer.mjs";

const pattern = /^test\/built-ins\/Temporal\/ZonedDateTime\/(from|compare|prototype\/(?:equals|since|until))\/(argument-propertybag-)?timezone-(case-insensitive|string(?:-(?:datetime|leap-second|multiple-offsets|sub-minute-offset|year-zero))?)\.js$/;

export function zoneBagSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,target,bag,kind] = hit, method = target.split("/").at(-1);
  if (kind === "case-insensitive" ? bag || method !== "from" : !bag) return;
  // This variant uses object spread. Its source must include CopyDataProperties.
  if (kind === "string-multiple-offsets" && method === "equals") return;
  const features = kind === "string-year-zero" ? ["Temporal","arrow-function"] : ["Temporal"];
  return {method,kind,features,profile:"temporalZoneBag"};
}

function expected(kind) {
  switch (kind) {
    case "case-insensitive": case "string-multiple-offsets": return [true];
    case "string-leap-second": return [true,false];
    case "string-datetime": return [...Array(21).fill(false),...Array(5).fill(true)];
    case "string-sub-minute-offset": return Array(10).fill(false);
    case "string-year-zero": return [false,false];
    case "string": return [true,true];
    default: assert.fail(kind);
  }
}

const leading = ["calendar","day","hour","microsecond","millisecond","minute",
  "month","monthCode","nanosecond","offset","second","timeZone"];
const allFields = [...leading,"year"];

export function durationNS(value,path) {
  for (const key of ["years","months","weeks","days"]) assert.equal(value[key],0,path);
  const {hours,minutes,seconds,milliseconds,microseconds,nanoseconds} = value;
  let n = BigInt(hours)*60n + BigInt(minutes);
  n = n*60n + BigInt(seconds);
  for (const amount of [milliseconds,microseconds,nanoseconds]) n = n*1000n + BigInt(amount);
  assert.equal(value.blank,n === 0n,path);
  return n;
}

// Run the same source in a second realm. The only proxy argument
// is the fresh object literal. Keep every branded peer unchanged.
export function observeZoneBag({path},script,ctx) {
  const {method,kind} = zoneBagSite(path);
  const Z = ctx.Temporal.ZonedDateTime, compare = method === "compare", create = method === "from";
  const sequence = expected(kind).flatMap(pass => compare ? [pass,pass] : [pass]);
  const errors = new Set(), results = new Set(), literals = new Set();
  let cursor = 0, checking = false, handled = 0;
  wrap(ctx.assert,"throws",(fn,receiver,args) => {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(checking,false,path);
    checking = true;
    const before = cursor, out = Reflect.apply(fn,receiver,args);
    assert.equal(cursor,before+1,path);
    checking = false;
    handled++;
    return out;
  });
  wrap(create || compare ? Z : Z.prototype,method,(fn,self,args) => {
    const at = compare ? cursor % 2 : 0;
    const success = sequence[cursor++], bag = args[at];
    assert.equal(success,!checking,path);
    assert.equal(args.length,compare ? 2 : 1,path);
    if (create || compare) assert.equal(self,Z,path);
    const peer = compare ? args[1-at] : self;
    if (!create) {
      assert.equal(Object.getPrototypeOf(peer),Z.prototype,path);
      assert.equal(peer.calendarId,"iso8601",path);
    }
    assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
    assert.ok(!literals.has(bag),path);
    literals.add(bag);
    assert.equal(typeof bag.timeZone,"string",path);
    const trace = [], traced = new Proxy(bag,{get(obj,k,r) {
      trace.push(k);
      return Reflect.get(obj,k,r);
    }});
    args[at] = traced;
    let value;
    try { value = Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(success,false,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    } finally {
      assert.deepEqual(trace,success ? allFields : leading,path);
    }
    assert.equal(success,true,path);
    const id = zoneIdentifier(bag.timeZone,path);
    const local = Date.UTC(bag.year,bag.month-1,bag.day,bag.hour ?? 0,bag.minute ?? 0);
    const n = BigInt(local)*1000000n-offsetNS(id);
    if (create) {
      assert.equal(Object.getPrototypeOf(value),Z.prototype,path);
      assert.equal(value.timeZoneId,id,path);
      assert.equal(value.calendarId,"iso8601",path);
      assert.equal(value.epochNanoseconds,n,path);
    } else {
      const m = peer.epochNanoseconds;
      if (compare) {
        const diff = at === 0 ? n-m : m-n;
        assert.equal(value,diff < 0n ? -1 : diff > 0n ? 1 : 0,path);
      } else if (method === "equals") {
        assert.equal(value,m === n && id === peer.timeZoneId,path);
      } else {
        assert.equal(Object.getPrototypeOf(value),ctx.Temporal.Duration.prototype,path);
        assert.equal(durationNS(value,path),method === "since" ? m-n : n-m,path);
      }
    }
    if (typeof value === "object") {
      assert.ok(!results.has(value) && value !== peer,path);
      results.add(value);
    }
    return value;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(cursor,sequence.length,path);
  assert.equal(handled,sequence.filter(ok=>!ok).length,path);
  assert.equal(errors.size,handled,path);
}
