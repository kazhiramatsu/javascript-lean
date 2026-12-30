import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pathRE = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|PlainMonthDay|ZonedDateTime)\/(prototype\/withCalendar\/)?calendar-(case-insensitive|string|undefined|invalid-iso-string|wrong-type|iso-string|string-leap-second)\.js$/;

export function calendarInputSite(path) {
  const hit = pathRE.exec(path);
  if (!hit) return;
  const [,family,proto,kind] = hit;
  const method = !!proto;
  if (method && (family === "PlainYearMonth" || family === "PlainMonthDay" || kind === "undefined")) return;
  if (!method && (kind === "iso-string" || kind === "string-leap-second")) return;
  const features = kind === "wrong-type" ? ["BigInt","Symbol","Temporal"] :
    kind === "undefined" && family === "ZonedDateTime" ? ["BigInt","Temporal"] : ["Temporal"];
  return {family,method,kind,features,profile:"temporalCalendarInput"};
}

const defaults = {
  PlainDate:[2020,12,24], PlainDateTime:[2020,12,24,12,34,56,123,456,789],
  PlainYearMonth:[2000,5], PlainMonthDay:[5,2], ZonedDateTime:[957270896987654321n,"UTC"]
};
const left = {
  PlainDate:[2000,5,2], PlainDateTime:[2000,5,2,15,23,30,987,654,321],
  PlainYearMonth:[2000,5], PlainMonthDay:[12,15], ZonedDateTime:[0n,"UTC"]
};
const special = Symbol("non-scalar calendar");
const dateFields = ["year","month","day"];
const timeFields = ["hour","minute","second","millisecond","microsecond","nanosecond"];

function plan({family,method,kind}) {
  switch (kind) {
    case "case-insensitive": return [["iSo8601"],["\u0130SO8601","RangeError"]];
    case "string": return [["iso8601"]];
    case "undefined": return [[undefined],[undefined]];
    case "invalid-iso-string": return (method ? ["","1997-12-04[u-ca=notacal]"] :
      ["","1997-12-04[u-ca=iso8601]","notacal","11111111","1111-11-11"]).map(x=>[x,"RangeError"]);
    case "wrong-type": {
      const large = method && family === "PlainDateTime" ? [19970327,-19970327] : [-19761118,19761118];
      return [null,true,1,1n,...large,1234567890,special,special,special].map(x=>[x,"TypeError"]);
    }
    case "string-leap-second": return [["2016-12-31T23:59:60"]];
    case "iso-string": return ["2020-01-01","2020-01-01T00:00:00.000000000","01-01","2020-01"]
      .flatMap(x=>[[x],[x+"[u-ca=iso8601]"]]);
    default: throw new Error("missing calendar observation "+kind);
  }
}

function fields(family,o) {
  if (family === "ZonedDateTime") return [o.epochNanoseconds,o.timeZoneId];
  if (family === "PlainYearMonth") return [o.year,o.month];
  if (family === "PlainMonthDay") return [Number(o.monthCode.slice(1)),o.day];
  return (family === "PlainDate" ? dateFields : dateFields.concat(timeFields)).map(k=>o[k]);
}

// Execute a fresh copy after the pristine run. The spread cases must
// change the argument count and preserve the exact (possibly BigInt)
// fields. A successful method leaves the receiver's other slots intact.
export function observeCalendarInput({path},script,ctx) {
  const site = calendarInputSite(path);
  runCalendarPlan(path,script,ctx,site,plan(site));
}

export function runCalendarPlan(path,script,ctx,{family,method,kind},rows,expectedReceiver) {
  const T = ctx.Temporal, ctor = T[family], proto = ctor.prototype;
  const getter = Object.getOwnPropertyDescriptor(proto,"calendarId");
  const results = new Set(), errors = new Set();
  let cursor = 0, expectedError, pending, peer, reads = 0, handled = 0;
  Object.defineProperty(proto,"calendarId",{...getter,get:new Proxy(getter.get,{
    apply(fn,self,args) {
      assert.equal(self,pending,path);
      assert.equal(args.length,0,path);
      const id = Reflect.apply(fn,self,args);
      assert.equal(id,"iso8601",path);
      pending = undefined;
      reads++;
      return id;
    }
  })});
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(expectedError,undefined,path);
    const before = cursor;
    expectedError = args[0];
    assert.ok(expectedError === ctx.TypeError || expectedError === ctx.RangeError,path);
    const out = Reflect.apply(fn,self,args);
    assert.equal(cursor,before+1,path);
    expectedError = undefined;
    handled++;
    return out;
  });
  function step(args,run) {
    assert.equal(pending,undefined,path);
    assert.ok(cursor < rows.length,path);
    const n = cursor++, [value,error] = rows[n];
    const base = method ? [] : kind === "undefined" ? defaults[family] : left[family];
    const suffix = method || kind === "undefined" ? [] :
      family === "PlainYearMonth" ? [1] : family === "PlainMonthDay" ? [1972] : [];
    const size = kind === "undefined" && n === 1 ? 0 : 1;
    assert.equal(args.length,base.length+size+suffix.length,path);
    assert.deepEqual(Array.from(args).slice(0,base.length),base,path);
    assert.deepEqual(Array.from(args).slice(base.length+size),suffix,path);
    const arg = args[base.length];
    if (value !== special) assert.equal(arg,value,path);
    else if (n === 7) assert.equal(typeof arg,"symbol",path);
    else {
      assert.equal(Object.getPrototypeOf(arg),n === 8 ? ctx.Object.prototype : T.Duration.prototype,path);
      assert.deepEqual(Reflect.ownKeys(arg),[],path);
    }
    assert.equal(expectedError,error ? ctx[error] : undefined,path);
    let result;
    try { result = run(); }
    catch (e) {
      assert.ok(error,path);
      assert.equal(e.constructor,expectedError,path);
      assert.equal(Object.getPrototypeOf(e),expectedError.prototype,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      throw e;
    }
    assert.equal(error,undefined,path);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    assert.ok(!results.has(result) && result !== peer,path);
    results.add(result);
    assert.deepEqual(fields(family,result),method ? fields(family,peer) : base,path);
    pending = result;
    return result;
  }
  if (method) {
    wrap(proto,"withCalendar",(fn,self,args)=>{
      if (expectedReceiver) assert.equal(self,expectedReceiver(),path);
      peer ??= self;
      assert.equal(self,peer,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      return step(args,()=>Reflect.apply(fn,self,args));
    });
  } else {
    const proxy = new Proxy(ctor,{construct(fn,args,target) {
      assert.equal(target,proxy,path);
      return step(args,()=>Reflect.construct(fn,args,target));
    }});
    T[family] = proxy;
  }
  script.runInContext(ctx,{timeout:1000});
  assert.equal(cursor,rows.length,path);
  assert.equal(errors.size,rows.filter(([,error])=>error).length,path);
  assert.equal(handled,errors.size,path);
  assert.equal(reads,results.size,path);
  assert.equal(reads+handled,rows.length,path);
  assert.equal(pending,undefined,path);
}
