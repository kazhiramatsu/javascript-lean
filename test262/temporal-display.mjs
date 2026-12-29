import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|ZonedDateTime)\/prototype\/(\w+)\/(balance-negative-time-units|negative-epochnanoseconds)\.js$/;
const fields = ["day","hour","minute","second","millisecond","microsecond","nanosecond"];
const methods = ["toJSON","toString","toPlainDateTime","toPlainTime"];

export function displaySite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,name,kind] = hit;
  const negative = kind === "negative-epochnanoseconds";
  const helper = name === "toPlainTime" || name === "toPlainDateTime";
  const getter = fields.includes(name);
  if (family === "Instant" && (!negative || helper || getter)) return;
  if (!methods.includes(name) && !getter) return;
  if (getter && (negative ? fields.indexOf(name) < 4 : name === "nanosecond")) return;
  return {family,name,negative,getter,helper,profile:helper ? "temporalDisplayHelper" : "temporalDisplay",
    features:["Temporal"]};
}

// Compute midnight and the second independently of Temporal. The epoch
// can be negative. The fractional second always lies in [0, 1e9).
function localFields(epoch,offset) {
  const n = epoch + offset;
  const fraction = (n % 1000000000n + 1000000000n) % 1000000000n;
  const date = new Date(Number((n - fraction) / 1000000n));
  const digits = String(fraction).padStart(9,"0").replace(/0+$/,"");
  return {
    iso:date.toISOString().slice(0,-5) + (digits ? "." + digits : ""),
    year:date.getUTCFullYear(),month:date.getUTCMonth()+1,day:date.getUTCDate(),
    hour:date.getUTCHours(),minute:date.getUTCMinutes(),second:date.getUTCSeconds(),
    millisecond:Number(fraction/1000000n),microsecond:Number(fraction/1000n%1000n),
    nanosecond:Number(fraction%1000n),
  };
}

export function observeDisplay({path},script,ctx) {
  const {family,name,negative,getter,helper} = displaySite(path);
  const proto = ctx.Temporal[family].prototype, zoned = family === "ZonedDateTime";
  const observed = [];
  let receiver;
  function inspect(self,args) {
    receiver ??= self;
    assert.equal(receiver,self,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(args.length,0,path);
    const offset = negative ? 0n : -120000000000n;
    if (zoned) {
      assert.equal(self.timeZoneId,negative ? "UTC" : "-00:02",path);
      assert.equal(BigInt(self.offsetNanoseconds),offset,path);
    }
    assert.equal(self.epochNanoseconds < 0n,negative,path);
    return localFields(self.epochNanoseconds,offset);
  }
  if (getter) {
    for (const key of fields) {
      const d = Object.getOwnPropertyDescriptor(proto,key);
      Object.defineProperty(proto,key,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
        const expected = inspect(self,args);
        observed.push(key);
        const actual = Reflect.apply(fn,self,args);
        assert.equal(actual,expected[key],path);
        return actual;
      }})});
    }
  } else {
    wrap(proto,name,(fn,self,args) => {
      const expected = inspect(self,args);
      observed.push(name);
      const result = Reflect.apply(fn,self,args);
      if (helper) {
        const date = name === "toPlainDateTime";
        const ctor = ctx.Temporal[date ? "PlainDateTime" : "PlainTime"];
        assert.equal(Object.getPrototypeOf(result),ctor.prototype,path);
        assert.notEqual(result,self,path);
        for (const k of date ? ["year","month",...fields] : fields.slice(1))
          assert.equal(result[k],expected[k],path);
      } else {
        const suffix = !zoned ? "Z" : negative ? "+00:00[UTC]" : "-00:02[-00:02]";
        assert.equal(result,expected.iso + suffix,path);
      }
      return result;
    });
  }
  script.runInContext(ctx,{timeout:1000});
  const start = fields.indexOf(name);
  const target = !getter || negative ? [name] : start < 4 ? fields.slice(start) :
    ["minute",...fields.slice(start)];
  assert.deepEqual(observed,target,path);
}
