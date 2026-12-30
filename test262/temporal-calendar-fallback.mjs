import assert from "node:assert/strict";
import { Script } from "node:vm";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/from\/(islamic(?:-rgsa)?)\.js$/;

export function calendarFallbackSite(path) {
  const m = pattern.exec(path);
  if (!m) return;
  return { profile:"temporalCalendarFallback", family:m[1], id:m[2],
    features:["Temporal","Intl.Era-monthcode"] };
}

// The untouched script runs first. In another realm trace the native
// algorithm's reads as well as both error objects seen by assert.throws.
export function observeCalendarFallback(row,script,ctx) {
  const {path} = row;
  const {family,id} = calendarFallbackSite(path);
  assert.equal(id,"islamic-rgsa",path);
  const holder = ctx.Temporal[family];
  const errors = new Set();
  const reads = [];
  let claims = 0, active = false;
  function wrap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.ok(!active && claims < 2,path);
    assert.equal(errors.size,claims,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(errors.size,++claims,path);
    return result;
  });
  wrap(holder,"from",(fn,self,args)=>{
    assert.equal(self,holder,path);
    assert.ok(active && errors.size === claims,path);
    assert.equal(args.length,1,path);
    const [x] = args;
    if (claims === 0) {
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      const prop = Object.getOwnPropertyDescriptor(x,"calendar");
      assert.deepEqual(prop,{value:id,writable:true,enumerable:true,configurable:true},path);
      args[0] = new Proxy(x,{get(target,key,receiver) {
        reads.push(key);
        return Reflect.get(target,key,receiver);
      }});
    } else {
      assert.equal(typeof x,"string",path);
      assert.ok(x.endsWith("[u-ca="+id+"]"),path);
    }
    try { Reflect.apply(fn,self,args); }
    catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
      assert.equal(e.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      throw e;
    }
    assert.fail("expected calendar rejection in "+path);
  });
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.deepEqual(reads,["calendar"],path);
  assert.equal(claims,2,path);
  assert.equal(errors.size,2,path);
}

// The two assertions use the same message. Pin the call that fails
// as well as the original error and both raw inputs.
const sources = new Map([
  ["test/intl402/Temporal/PlainDate/from/islamic.js","963e01addf59301fb805eecc3c23608f9b460bf9bb8908fa36db9e99835efaa6"],
  ["test/intl402/Temporal/PlainDateTime/from/islamic.js","57f0857eb36ab5e20579679d59c1b65cf9795aed1c1bf7543f7d749e78327306"],
  ["test/intl402/Temporal/PlainMonthDay/from/islamic.js","97567e02b48647eabb4345827c5569558b9d4c9cc6fba62dcb9da09782d67007"],
  ["test/intl402/Temporal/PlainYearMonth/from/islamic.js","3bea8ece2d4d01d7dd2c3b79046a4c0239179a9427241856ee657d53912d48e2"],
  ["test/intl402/Temporal/ZonedDateTime/from/islamic.js","378390b97021a13eba315e91f28e684a90ec956a7e4a65157ea8a337be4d1a27"],
]);

export const fallbackFiles = [...sources.keys()];
export const fallbackConflict = path => sources.has(path);

export function validateCalendarFallback(row,profile) {
  const site = calendarFallbackSite(row.path);
  assert.ok(site && fallbackConflict(row.path),row.path);
  assert.equal(profile,site.profile,row.path);
  assert.equal(row.sha256,sources.get(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],site.features,[],["assert.js","sta.js"]],row.path);
}

export const fallbackFailure = "fallback for calendar ID 'islamic' only supported in Intl.DateTimeFormat constructor, not Temporal Expected a RangeError to be thrown but no exception was thrown at all";

export function observeFallbackConflict(row,script,original,ctx) {
  const {path} = row;
  const {family,id} = calendarFallbackSite(path);
  const error = new Script("Test262Error.prototype");
  function checkFailure(realm) {
    const proto = error.runInContext(realm,{timeout:1000});
    assert.throws(()=>script.runInContext(realm,{timeout:1200}),e =>
      Object.getPrototypeOf(e) === proto && e.message === fallbackFailure,path);
  }
  checkFailure(original);
  const holder = ctx.Temporal[family];
  const read = Object.getOwnPropertyDescriptor(holder.prototype,"calendarId").get;
  let active = false, claims = 0, calls = 0, rejected = 0, accepted = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(args.length,3,path);
    assert.ok(!active && claims < 2 && claims === calls,path);
    active = true;
    claims++;
    try { return Reflect.apply(fn,self,args); }
    finally {
      active = false;
      assert.equal(claims,calls,path);
    }
  }});
  holder.from = new Proxy(holder.from,{apply(fn,self,args) {
    assert.equal(self,holder,path);
    assert.ok(active && ++calls === claims,path);
    assert.equal(args.length,1,path);
    const [x] = args;
    if (calls === 1) {
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(x,"calendar"),
        {value:id,writable:true,enumerable:true,configurable:true},path);
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.equal(e.constructor,ctx.RangeError,path);
        rejected++;
        throw e;
      }
      assert.fail("expected a property bag rejection in "+path);
    }
    assert.equal(rejected,1,path);
    assert.equal(typeof x,"string",path);
    assert.ok(x.endsWith("[u-ca="+id+"]"),path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(value),holder.prototype,path);
    assert.equal(Reflect.apply(read,value,[]),"islamic-civil",path);
    accepted++;
    return value;
  }});
  checkFailure(ctx);
  assert.deepEqual([claims,calls,rejected,accepted],[2,2,1,1],path);
}
