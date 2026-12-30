import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|ZonedDateTime)\/(?:(prototype)\/(\w+)\/)?timezone-(case-insensitive|string(?:-(?:datetime|leap-second|multiple-offsets|sub-minute-offset|year-zero))?)\.js$/;

export function transferSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method=family,kind] = hit;
  const construct = !proto, format = method === "toString";
  if (construct) {
    if (family !== "ZonedDateTime" || method !== family ||
        !["string","string-sub-minute-offset","case-insensitive"].includes(kind)) return;
  } else if (family === "Instant" ? !(format ? kind !== "case-insensitive" : method === "toZonedDateTimeISO")
    : family === "ZonedDateTime" ? method !== "withTimeZone" : method !== "toZonedDateTime") return;
  const features = kind === "string-year-zero" ? ["Temporal","arrow-function"] : ["Temporal"];
  return {family,method,kind,construct,format,features,profile:"temporalTransfer"};
}

function expected(kind,construct) {
  switch (kind) {
    case "case-insensitive": case "string-multiple-offsets": return [true];
    case "string-leap-second": return [true,false];
    case "string-datetime": return [...Array(21).fill(false),...Array(5).fill(true)];
    case "string-sub-minute-offset": return Array(construct ? 5 : 10).fill(false);
    case "string-year-zero": return [false,false];
    case "string": return [true,true];
    default: assert.fail(kind);
  }
}

export { identifier as zoneIdentifier, delta as offsetNS };

function identifier(x,path) {
  // All successful cases have a literal minute offset, UTC or a final
  // annotation. A zero offset identifier and the UTC identifier differ.
  const annotation = x.match(/\[([^\]]+)\]$/);
  const raw = annotation ? annotation[1] : x;
  if (raw.toUpperCase() === "UTC" || raw.endsWith("Z")) return "UTC";
  const offset = raw.match(/[+-]\d\d:\d\d$/);
  assert.ok(offset,path);
  return offset[0];
}

function delta(id) {
  if (id === "UTC") return 0n;
  const minutes = BigInt(id.slice(1,3))*60n + BigInt(id.slice(4));
  return minutes * (id[0] === "-" ? -60n : 60n) * 1000000000n;
}

// Independently check the recorded identifier and the implied UTC
// coordinate. The unchanged Script runs first in its own realm.
export function observeTransfer({path},script,ctx) {
  const {family,method,kind,construct,format} = transferSite(path);
  const ctor = ctx.Temporal[family], zoned = ctx.Temporal.ZonedDateTime;
  const sequence = expected(kind,construct), errors = new Set(), results = new Set();
  let cursor = 0, self, checking = false, handled = 0;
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
  function invoke(x,call) {
    assert.equal(typeof x,"string",path);
    const success = sequence[cursor++];
    assert.equal(success,!checking,path);
    let value;
    try { value = call(); }
    catch (error) {
      assert.equal(success,false,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.equal(success,true,path);
    const id = identifier(x,path);
    if (format) {
      const wall = new Date(Number(delta(id) / 1000000n)).toISOString().slice(0,19);
      assert.equal(value,wall+(id === "UTC" ? "+00:00" : id),path);
    } else {
      assert.equal(Object.getPrototypeOf(value),zoned.prototype,path);
      assert.ok(!results.has(value) && value !== self,path);
      results.add(value);
      assert.equal(value.timeZoneId,id,path);
      assert.equal(value.calendarId,"iso8601",path);
      const civil = family === "PlainDate" || family === "PlainDateTime";
      const local = civil ? BigInt(Date.UTC(self.year,self.month-1,self.day))*1000000n : 0n;
      assert.equal(value.epochNanoseconds,civil ? local-delta(id) : 0n,path);
    }
    return value;
  }
  if (construct) {
    const proxy = new Proxy(ctor,{construct(fn,args,nt) {
      assert.equal(nt,proxy,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],0n,path);
      return invoke(args[1],()=>Reflect.construct(fn,args,nt));
    }});
    ctx.Temporal[family] = proxy;
  } else {
    wrap(ctor.prototype,method,(fn,receiver,args) => {
      self ??= receiver;
      assert.equal(receiver,self,path);
      assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
      assert.equal(args.length,1,path);
      if (!format) return invoke(args[0],()=>Reflect.apply(fn,self,args));
      const reads = [], bag = args[0];
      assert.deepEqual(Reflect.ownKeys(bag),["timeZone"],path);
      const traced = new Proxy(bag,{get(obj,key,r) {
        reads.push(key);
        return Reflect.get(obj,key,r);
      }});
      try { return invoke(bag.timeZone,()=>Reflect.apply(fn,self,[traced])); }
      finally {
        assert.deepEqual(reads,["fractionalSecondDigits","roundingMode","smallestUnit","timeZone"],path);
      }
    });
  }
  script.runInContext(ctx,{timeout:1000});
  assert.equal(cursor,sequence.length,path);
  assert.equal(handled,sequence.filter(ok=>!ok).length,path);
  assert.equal(errors.size,handled,path);
}
