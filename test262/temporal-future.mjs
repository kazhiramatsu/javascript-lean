import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Script } from "node:vm";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(?:(from|compare|prototype\/(?:equals|withCalendar))\/)?future-calendar\.js$/;
const calendarIndex = {PlainDate:3,PlainDateTime:9,PlainMonthDay:2,PlainYearMonth:2,ZonedDateTime:2};

export function futureSite(path) {
  const parts = pattern.exec(path);
  if (!parts) return;
  const family = parts[1], op = parts[2]?.split("/").at(-1) ?? "constructor";
  if (family === "PlainMonthDay" && op === "compare") return;
  if ((family === "PlainMonthDay" || family === "PlainYearMonth") && op === "withCalendar") return;
  return {family,op};
}

// Read the ordered roster from the audited declaration. The helper is
// executed in a fresh realm and its entire array must agree in both modes.
const model = readFileSync(new URL("../lean/Test262TemporalFutureCalendars.lean",import.meta.url),"utf8");
const names = JSON.parse(/^def names : List String :=\s*(\[[^\]]+\])/m.exec(model)[1]);
const lookup = new Script("({ names: TemporalHelpers.NotYetSupportedCalendars, RangeError, Object })");
function readRealm(ctx,path) {
  const scope = lookup.runInContext(ctx,{timeout:1000});
  assert.ok(Array.isArray(scope.names),path);
  assert.deepEqual(Array.from(scope.names),names,path);
  return scope;
}

function shape(family,calendar) {
  if (family === "PlainMonthDay") return {monthCode:"M01",day:1,calendar};
  if (family === "PlainYearMonth") return {year:1970,month:1,calendar};
  const date = {year:1970,month:1,day:1};
  if (family === "ZonedDateTime") date.timeZone = "UTC";
  return {...date,calendar};
}

function expected(family,calendar) {
  const year = [1970,1,1];
  switch (family) {
    case "PlainDate": return [...year,calendar];
    case "PlainDateTime": return [...year,0,0,0,0,0,0,calendar];
    case "PlainMonthDay": return [1,1,calendar,1970];
    case "PlainYearMonth": return [1970,1,calendar,1];
    case "ZonedDateTime": return [0n,"UTC",calendar];
    default: assert.fail(family);
  }
}

export function observeFuture(row,script,original,ctx) {
  const {path} = row, {family,op} = futureSite(path);
  readRealm(original,path);
  const scope = readRealm(ctx,path);
  const C = ctx.Temporal[family], P = C.prototype;
  const ctor = op === "constructor", compare = op === "compare";
  const member = op === "equals" || op === "withCalendar";
  const perName = ctor || op === "withCalendar" ? 1 : compare ? 4 : 2;
  const errors = new Set();
  let claims = 0, calls = 0, valid;
  function attempt(target,args,run) {
    assert.equal(calls,claims,path);
    const id = names[Math.floor(calls / perName)], part = calls++ % perName;
    assert.equal(typeof id,"string",path);
    if (ctor) {
      assert.equal(args[calendarIndex[family]],id,path);
      assert.deepEqual([...args],expected(family,id),path);
    } else {
      assert.equal(target,member ? valid : C,path);
      assert.equal(args.length,compare ? 2 : 1,path);
      const index = part >= 2 ? 1 : 0;
      if (compare) assert.equal(args[1-index],valid,path);
      const arg = args[index];
      if (op === "withCalendar") assert.equal(arg,id,path);
      else if (part % 2 === 0) {
        const zone = family === "ZonedDateTime" ? "[UTC]" : "";
        assert.equal(arg,"1970-01-01"+zone+"[u-ca="+id+"]",path);
      } else {
        assert.equal(Object.getPrototypeOf(arg),scope.Object.prototype,path);
        const fields = shape(family,id);
        assert.deepEqual(Reflect.ownKeys(arg),Object.keys(fields),path);
        assert.deepEqual({...arg},fields,path);
      }
    }
    try {
      run();
    } catch (error) {
      assert.equal(Object.getPrototypeOf(error),scope.RangeError.prototype,path);
      assert.equal(error.constructor,scope.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.fail("missing RangeError: "+path);
  }
  if (ctor || member || compare) {
    ctx.Temporal[family] = new Proxy(C,{construct(fn,args,newTarget) {
      const run = () => Reflect.construct(fn,args,newTarget);
      if (ctor) return attempt(undefined,args,run);
      assert.equal(calls,0,path);
      assert.equal(valid,undefined,path);
      valid = run();
      assert.equal(Object.getPrototypeOf(valid),P,path);
      assert.equal(valid.calendarId,"iso8601",path);
      return valid;
    }});
  }
  if (!ctor) {
    const holder = member ? P : C;
    holder[op] = new Proxy(holder[op],{apply(fn,self,args) {
      // The compare constructor is proxied to observe the valid operand.
      if (compare) assert.equal(self,ctx.Temporal[family],path);
      return attempt(compare ? C : self,args,() => Reflect.apply(fn,self,args));
    }});
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(args[0],scope.RangeError,path);
    assert.equal(typeof args[1],"function",path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(calls,++claims,path);
    assert.equal(errors.size,claims,path);
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(claims,names.length*perName,path);
  if (compare || member) {
    assert.equal(new Script("okDate").runInContext(ctx,{timeout:1000}),valid,path);
    assert.equal(valid.calendarId,"iso8601",path);
  }
  readRealm(ctx,path);
}
