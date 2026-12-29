import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainTime|ZonedDateTime)\/(prototype\/)?(from|compare|equals|since|until|withPlainTime|toPlainDateTime|toZonedDateTime)\/(plaintime-)?argument-zoneddatetime-(negative-epochnanoseconds|balance-negative-time-units)\.js$/;

export function epochSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method,prefix,kind] = hit;
  const negative = kind === "negative-epochnanoseconds";
  const compare = method === "compare", from = method === "from";
  const duration = method === "until" || method === "since";
  const wrapped = method === "toZonedDateTime";
  if (!!prefix !== (wrapped && !negative) || !!proto === (compare || from)) return;
  if ((compare && !negative) ||
      (family === "PlainDate") !== (wrapped || method === "toPlainDateTime")) return;
  if (family === "ZonedDateTime" && method !== "withPlainTime") return;
  if (family === "PlainTime" && method === "withPlainTime") return;
  const helper = from || duration || method === "toPlainDateTime" ||
    (family === "PlainDateTime" && method === "withPlainTime");
  return {family,method,negative,member:!!proto,compare,from,duration,wrapped,
    profile:helper ? "temporalEpochHelper" : "temporalEpoch",features:["Temporal"]};
}

const day = 86400_000_000_000n;
const clock = t => (((BigInt(t.hour) * 60n + BigInt(t.minute)) * 60n + BigInt(t.second)) *
  1000n + BigInt(t.millisecond)) * 1000_000n + BigInt(t.microsecond) * 1000n + BigInt(t.nanosecond);
const midnight = v => BigInt(Date.UTC(v.year,v.month-1,v.day)) * 1000_000n;
const remainder = x => ((x % day) + day) % day;
const difference = d => (((((BigInt(d.days)*24n+BigInt(d.hours))*60n+BigInt(d.minutes))*60n+
  BigInt(d.seconds))*1000n+BigInt(d.milliseconds))*1000n+BigInt(d.microseconds))*1000n+BigInt(d.nanoseconds);

// Reconstruct the local coordinate with Date's UTC midnight and the
// integer subday fields. Check the argument again after the operation.
export function observeEpoch({path},script,ctx) {
  const {family,method,negative,member,compare,from,duration,wrapped} = epochSite(path);
  const ctor = ctx.Temporal[family], time = family === "PlainTime";
  const epoch = negative ? -13849764_999_999_999n : 3661_001_001_001n;
  const offset = negative ? 0n : -120_000_000_000n;
  const local = epoch + offset;
  let count = 0, source, peer;
  wrap(member ? ctor.prototype : ctor,method,(fn,self,args) => {
    assert.equal(args.length,compare ? 2 : 1,path);
    if (member) assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
    else assert.equal(self,ctor,path);
    if (wrapped) {
      assert.deepEqual(Reflect.ownKeys(args[0]).sort(),["plainTime","timeZone"],path);
      assert.equal(args[0].timeZone,"UTC",path);
    }
    const index = compare ? 1-count : 0;
    const arg = wrapped ? args[0].plainTime : args[index];
    source ??= arg;
    assert.equal(arg,source,path);
    assert.equal(Object.getPrototypeOf(arg),ctx.Temporal.ZonedDateTime.prototype,path);
    assert.equal(arg.epochNanoseconds,epoch,path);
    assert.equal(BigInt(arg.offsetNanoseconds),offset,path);
    assert.equal(midnight(arg)+clock(arg),local,path);
    if (compare) {
      peer ??= args[count];
      assert.equal(args[count],peer,path);
      assert.equal(Object.getPrototypeOf(peer),ctor.prototype,path);
    }
    ++count;
    const result = Reflect.apply(fn,self,args);
    assert.equal(arg.epochNanoseconds,epoch,path);
    if (compare) assert.equal(result,0,path);
    else if (method === "equals") assert.equal(result,true,path);
    else {
      assert.ok(result !== arg && result !== self,path);
      if (duration) {
        assert.equal(Object.getPrototypeOf(result),ctx.Temporal.Duration.prototype,path);
        assert.deepEqual([result.years,result.months,result.weeks],[0,0,0],path);
        const elapsed = time ? clock(self)-remainder(local) : midnight(self)+clock(self)-local;
        assert.equal(difference(result),method === "since" ? elapsed : -elapsed,path);
      } else {
        const zoned = wrapped || family === "ZonedDateTime";
        const output = zoned ? "ZonedDateTime" : time ? "PlainTime" : "PlainDateTime";
        assert.equal(Object.getPrototypeOf(result),ctx.Temporal[output].prototype,path);
        assert.equal(clock(result),remainder(local),path);
        if (!time) assert.equal(midnight(result),from ? local-remainder(local) : midnight(self),path);
        if (zoned) {
          assert.equal(result.timeZoneId,"UTC",path);
          assert.equal(result.epochNanoseconds,midnight(self)+remainder(local),path);
        }
      }
    }
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,compare ? 2 : 1,path);
}
