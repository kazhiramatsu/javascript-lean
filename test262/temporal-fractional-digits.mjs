import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { displayOrder } from "./temporal-string-precision.mjs";

const route = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainTime|PlainDateTime|ZonedDateTime)\/prototype\/toString\/(?:fractionalseconddigits-(negative|number|non-integer|nan|out-of-range|exact-number-of-digits)|(balance-subseconds|blank-duration-precision|basic))\.js$/;

export function fractionalDigitsSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const family = hit[1], kind = hit[2] ?? hit[3];
  let calls, receivers = 1, errors = 0;
  if (kind === "basic") {
    calls = receivers = {Instant:2,PlainDate:3,PlainDateTime:1}[family];
    if (calls === undefined) return;
  } else {
    if (family === "PlainDate") return;
    switch (kind) {
      case "negative":
        if (!["Instant","PlainDateTime","ZonedDateTime"].includes(family)) return;
        calls = 1;
        break;
      case "nan": calls = errors = 1; break;
      case "non-integer": calls = 3; errors = 1; break;
      case "out-of-range": calls = errors = 4; break;
      case "number":
        receivers = family === "Duration" ? 2 : 4;
        calls = family === "Duration" ? 8 : family === "PlainDateTime" ? 15 : 11;
        break;
      default:
        if (family !== "Duration") return;
        if (kind === "balance-subseconds") calls = receivers = 2;
        if (kind === "blank-duration-precision") calls = 8;
        if (kind === "exact-number-of-digits") { calls = 16; receivers = 4; }
        break;
    }
  }
  const big = (family === "Instant" || family === "ZonedDateTime") &&
    ["negative","number","basic"].includes(kind);
  const features = big ? ["BigInt","Temporal"] : ["Temporal"];
  const bags = ["negative","basic","balance-subseconds"].includes(kind) ? 0 : calls;
  return {profile:"temporalFractionalDigits",family,calls,receivers,bags,errors,features};
}

// First execute the unmodified Script. In the observation realm check
// every property read, the identity of each receiver, all returned
// strings and the abrupt completion at the offending fractional width.
export function traceDigitCalls({path},script,ctx,{family,calls,receivers,bags,errors,details,invalidUnit}) {
  const proto = ctx.Temporal[family].prototype;
  const objects = new Set(), options = new Set(), thrown = new Set();
  const order = displayOrder[family];
  let count = 0, compared = 0, pending, rejecting = false;
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(pending,undefined,path);
    assert.equal(rejecting,false,path);
    rejecting = true;
    const before = thrown.size;
    const value = Reflect.apply(fn,self,args);
    assert.equal(thrown.size,before+1,path);
    rejecting = false;
    return value;
  });
  wrap(proto,"toString",(fn,self,args)=>{
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(pending,undefined,path);
    assert.ok(args.length <= 1,path);
    details?.push({self,args});
    objects.add(self);
    count++;
    const [bag] = args, reads = [];
    let forwarded = args, desc;
    if (bag !== undefined) {
      assert.equal(Object.getPrototypeOf(bag),typeof bag === "function" ? ctx.Function.prototype : ctx.Object.prototype,path);
      assert.ok(!options.has(bag),path);
      options.add(bag);
      desc = Object.getOwnPropertyDescriptors(bag);
      const observed = new Proxy(bag,{
        get(obj,key,receiver) {
          assert.equal(receiver,observed,path);
          reads.push(key);
          return Reflect.get(obj,key,receiver);
        }
      });
      forwarded = [observed];
    }
    try { pending = Reflect.apply(fn,self,forwarded); }
    catch (error) {
      assert.ok(rejecting,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.ok(!thrown.has(error),path);
      const n = desc?.fractionalSecondDigits?.value;
      assert.equal(typeof n,"number",path);
      if (invalidUnit !== undefined) {
        assert.equal(desc.smallestUnit?.value,invalidUnit,path);
        assert.ok(0 <= Math.floor(n) && Math.floor(n) <= 9,path);
        assert.deepEqual(reads,order,path);
      } else {
        assert.ok(!(0 <= Math.floor(n) && Math.floor(n) <= 9),path);
        assert.deepEqual(reads,order.slice(0,order.indexOf("fractionalSecondDigits")+1),path);
      }
      thrown.add(error);
      throw error;
    } finally {
      if (desc) assert.deepEqual(Object.getOwnPropertyDescriptors(bag),desc,path);
    }
    assert.equal(rejecting,false,path);
    assert.equal(typeof pending,"string",path);
    assert.deepEqual(reads,desc ? order : [],path);
    return pending;
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(typeof pending,"string",path);
    assert.equal(args[0],pending,path);
    assert.equal(args[1],pending,path);
    const result = Reflect.apply(fn,self,args);
    compared++;
    pending = undefined;
    return result;
  });
  script.runInContext(ctx,{timeout:1500});
  assert.equal(rejecting,false,path);
  assert.equal(pending,undefined,path);
  assert.deepEqual([count,compared,objects.size,options.size,thrown.size],
    [calls,calls-errors,receivers,bags,errors],path);
}

export function observeFractionalDigits(row,script,ctx) {
  traceDigitCalls(row,script,ctx,fractionalDigitsSite(row.path));
}
