import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathShape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/with)\/calendarresolvefields-error-ordering-(chinese|gregory|japanese)\.js$/;

export function isFault(path) {
  const m = pathShape.exec(path);
  if (!m) return false;
  const [, family, method, calendar] = m;
  if (method === "prototype/with") return calendar !== "chinese";
  return calendar === "chinese" || family === "PlainDate" || family === "PlainYearMonth";
}

function binding(ctx, family) {
  const name = family[0].toLowerCase() + family.slice(1);
  return new Script(name).runInContext(ctx, { timeout:1000 });
}

function inspect(value, ctx, family, calendar, path) {
  assert.equal(Object.getPrototypeOf(value),ctx.Temporal[family].prototype,path);
  assert.equal(value.calendarId,calendar,path);
  assert.deepEqual([value.year,value.month,value.monthCode],[2020,5,"M05"],path);
  if (family !== "PlainYearMonth") assert.equal(value.day,15,path);
  if (family === "ZonedDateTime" || family === "PlainDateTime") {
    assert.deepEqual([value.hour,value.minute,value.second],[12,0,0],path);
  }
  if (family === "ZonedDateTime") {
    const tokyo = calendar === "japanese";
    assert.equal(value.timeZoneId,tokyo ? "Asia/Tokyo" : "UTC",path);
    assert.equal(value.epochNanoseconds,BigInt(Date.UTC(2020,4,15,tokyo ? 3 : 12))*1000000n,path);
  }
}

// Rerun in an independent realm. Count native throws at the method,
// before assert.throws can intercept them. Only the original run earns
// an observation. The argument descriptors distinguish an own undefined
// field from an omitted field even though both have an undefined value.
export function observeFault(row, script, original, ctx) {
  const {path} = row;
  assert.ok(isFault(path),path);
  const [, family, method, calendar] = pathShape.exec(path);
  const change = method === "prototype/with";
  const yearMonth = family === "PlainYearMonth";
  const short = !change && yearMonth && calendar === "gregory";
  const typeCount = change ? (yearMonth ? 2 : 3) : short ? 2 : yearMonth ? 5 : 4;
  const count = typeCount + (short ? 1 : 2);
  const C = ctx.Temporal[family], P = C.prototype;
  const errors = new Set(), bags = new Set();
  let receiver, current, claims = 0, undef = 0;
  function bag(value) {
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    assert.ok(!bags.has(value),path);
    bags.add(value);
    for (const k of Reflect.ownKeys(value)) {
      const desc = Object.getOwnPropertyDescriptor(value,k);
      assert.ok(desc.enumerable && desc.writable && desc.configurable && "value" in desc,path);
      if (desc.value === undefined) {
        assert.ok(["year","eraYear","month","monthCode"].includes(k),path);
        undef++;
      }
    }
  }
  function invoke(fn,self,args) {
    assert.ok(current && !current.called,path);
    current.called = true;
    assert.equal(self,change ? receiver : C,path);
    if (change) inspect(self,ctx,family,calendar,path);
    else assert.equal(args[0].calendar,calendar,path);
    assert.ok(args.length === 1 || args.length === 2,path);
    bag(args[0]);
    if (args.length === 2) {
      bag(args[1]);
      assert.deepEqual(Reflect.ownKeys(args[1]),["overflow"],path);
      assert.equal(args[1].overflow,"reject",path);
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(error.constructor,current.ctor,path);
      assert.equal(Object.getPrototypeOf(error),current.ctor.prototype,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.fail("unexpected calendar conversion in " + path);
  }
  C.from = new Proxy(C.from,{apply(fn,self,args) {
    if (!change) return invoke(fn,self,args);
    assert.ok(!receiver && !current,path);
    assert.equal(self,C,path);
    assert.equal(args.length,1,path);
    bag(args[0]);
    receiver = Reflect.apply(fn,self,args);
    inspect(receiver,ctx,family,calendar,path);
    return receiver;
  }});
  if (change) P.with = new Proxy(P.with,{apply:invoke});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.ok(!current,path);
    const ctor = claims < typeCount ? ctx.TypeError : ctx.RangeError;
    assert.equal(args[0],ctor,path);
    current = { ctor, called:false };
    const result = Reflect.apply(fn,self,args);
    assert.ok(current.called,path);
    assert.equal(errors.size,++claims,path);
    current = undefined;
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(claims,count,path);
  assert.equal(undef,!change && yearMonth && !short ? 3 : 1,path);
  if (change) {
    assert.equal(binding(ctx,family),receiver,path);
    inspect(receiver,ctx,family,calendar,path);
    const first = binding(original,family);
    assert.notEqual(first,receiver,path);
    inspect(first,original,family,calendar,path);
  }
}
