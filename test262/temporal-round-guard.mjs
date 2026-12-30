import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
function add(family, file, calls = 1, types = 0, returns = 0) {
  const path = "test/built-ins/Temporal/" + family + "/prototype/round/" + file + ".js";
  sites.set(path,{profile:"temporalRoundGuard", features:["Temporal"], family, calls, types, returns});
}
add("Instant","allow-increments-that-divide-evenly-into-solar-days",1,0,1);
add("Instant","throws-on-increments-that-do-not-divide-evenly",6);
add("Instant","throws-without-smallest-unit",2);
add("PlainDateTime","roundingincrement-does-not-divide",7);
add("PlainDateTime","throws-argument-object-insufficient-data");
add("PlainDateTime","throws-argument-object");
add("PlainDateTime","throws-no-argument",1,1);
add("PlainDateTime","throws-undefined",1,1);
add("PlainTime","roundingincrement-invalid",12);
add("PlainTime","smallestunit-missing",3,1);
add("ZonedDateTime","day-rounding-out-of-range");
add("ZonedDateTime","throws-on-invalid-increments",13);
add("ZonedDateTime","throws-without-parameter",1,1);
add("ZonedDateTime","throws-without-smallestunit",2);

export const roundGuardSite = path => sites.get(path);
const realm = new Script("({T:Temporal,A:assert,R:RangeError,E:TypeError,O:Object})");
const order = ["roundingIncrement","roundingMode","smallestUnit"];
const limits = {day:1,hour:24,minute:60,second:60,millisecond:1000,microsecond:1000,nanosecond:1000};
const perDay = {hour:24,minute:1440,second:86400,millisecond:86400000,microsecond:86400000000,nanosecond:86400000000000};
const day = 86400000000000n;

// Independently classify the plain data bags in these sources. The
// successful case is a positive Instant rounded to nearest, ties upward.
function classify({R,E},family,self,options) {
  if (options === undefined) return E;
  const {smallestUnit,roundingIncrement:n = 1} = options;
  if (!smallestUnit) return R;
  const u = smallestUnit.replace(/s$/,"");
  const solar = family === "Instant";
  const divisor = (solar ? perDay : limits)[u];
  if (!divisor || n < 1 || divisor % n || (!solar && u !== "day" && n === divisor)) return R;
  if (family === "ZonedDateTime" && u === "day" && self.timeZoneId === "UTC" &&
      self.epochNanoseconds === day * 100000000n) return R;
  assert.ok(solar && self.epochNanoseconds >= 0n && options.roundingMode === undefined);
  const width = day / BigInt(divisor) * BigInt(n);
  return (self.epochNanoseconds + width / 2n) / width * width;
}

export function observeRoundGuard({path},script,ctx) {
  const {family,calls,types,returns} = sites.get(path);
  const env = realm.runInContext(ctx,{timeout:1000});
  const {T,A,O,E} = env, owner = T[family].prototype;
  const fresh = new Set(), caught = new Set();
  let target, original, expected, thrown, n = 0, typeErrors = 0, success = 0;
  owner.round = new Proxy(owner.round,{apply(fn,self,args) {
    assert.ok(!thrown && ++n <= calls,path);
    assert.equal(Object.getPrototypeOf(self),owner,path);
    if (!target) {
      target = self;
      original = self.toString();
    }
    assert.equal(self,target,path);
    assert.ok(args.length <= 1,path);
    const options = args[0], log = [];
    if (options !== undefined) {
      assert.equal(Object.getPrototypeOf(options),O.prototype,path);
      assert.ok(!fresh.has(options),path);
      fresh.add(options);
      for (const k of Reflect.ownKeys(options)) {
        assert.ok(order.includes(k),path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(options,k),
          {value:options[k],writable:true,enumerable:true,configurable:true},path);
      }
      args[0] = new Proxy(options,{get(obj,k,receiver) {
        log.push(k);
        return Reflect.get(obj,k,receiver);
      }});
    }
    const result = classify(env,family,self,options);
    const check = () => {
      assert.equal(self.toString(),original,path);
      assert.deepEqual(log,options === undefined ? [] : order,path);
    };
    if (typeof result === "bigint") {
      assert.equal(expected,undefined,path);
      const value = Reflect.apply(fn,self,args);
      check();
      assert.notEqual(value,target,path);
      assert.equal(Object.getPrototypeOf(value),owner,path);
      assert.equal(value.epochNanoseconds,result,path);
      ++success;
      return value;
    }
    assert.equal(expected,result,path);
    try {
      Reflect.apply(fn,self,args);
    } catch (err) {
      check();
      assert.equal(err.constructor,expected,path);
      assert.equal(Object.getPrototypeOf(err),expected.prototype,path);
      assert.ok(!caught.has(err),path);
      caught.add(err);
      if (expected === E) ++typeErrors;
      thrown = err;
      throw err;
    }
    assert.fail(path);
  }});
  A.throws = new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(self,A,path);
    assert.equal(expected,undefined,path);
    expected = args[0];
    const value = Reflect.apply(fn,self,args);
    assert.ok(thrown,path);
    expected = thrown = undefined;
    return value;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([n,typeErrors,caught.size,success,expected,thrown],
    [calls,types,calls-returns,returns,undefined,undefined],path);
}
