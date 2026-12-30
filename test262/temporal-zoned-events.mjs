import assert from "node:assert/strict";
import { monitorBags, expectedReads } from "./temporal-bag-events.mjs";
import { fieldOrder, fieldHint } from "./temporal-field-events.mjs";

const request = /^test\/built-ins\/Temporal\/ZonedDateTime\/(compare|prototype\/(equals|round|getTimeZoneTransition))\/order-of-operations\.js$/;
export function zonedEventsSite(path) {
  const hit = request.exec(path);
  if (hit) return {method:hit[2] ?? hit[1],features:["Temporal"],profile:"temporalZonedEvents"};
}

// Derive UTC coordinates without calling the monitored method.
function epoch(raw) {
  const {year,month,day,hour,minute,second,millisecond,microsecond,nanosecond} = raw;
  const d = new Date(0);
  d.setUTCFullYear(year,month-1,day);
  d.setUTCHours(hour,minute,second,millisecond);
  return BigInt(d.getTime())*1000000n + BigInt(microsecond)*1000n + BigInt(nanosecond);
}

export function observeZonedEvents(row,script,ctx) {
  const {path} = row, {method} = zonedEventsSite(path);
  const monitor = monitorBags(ctx,path);
  const {T,bags,events,comparisons} = monitor;
  const ctor = T.ZonedDateTime;
  const compare = method === "compare", rounding = method === "round";
  const owner = compare ? ctor : ctor.prototype;
  let calls = 0;
  owner[method] = new Proxy(owner[method],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      if (compare) assert.equal(self,owner,path);
      else {
        assert.equal(Object.getPrototypeOf(self),owner,path);
        assert.equal(self.timeZoneId,"UTC",path);
      }
      assert.equal(monitor.log.length,0,path);
      assert.equal(events.length,0,path);
      assert.equal(bags.length,compare || rounding ? 2 : 1,path);
      assert.equal(args.length,compare ? 2 : 1,path);
      const expected = [];
      for (const [i,arg] of args.entries()) {
        const bag = bags[i];
        assert.equal(arg,bag.proxy,path);
        if (rounding) {
          expected.push(...expectedReads(bag,["roundingIncrement","roundingMode","smallestUnit"],
            k => k === "roundingIncrement" ? "valueOf" : "toString"));
        } else if (method === "getTimeZoneTransition") {
          expected.push(...expectedReads(bag,["direction"],"toString"));
        } else {
          expected.push(...expectedReads(bag,fieldOrder("ZonedDateTime",false),fieldHint));
        }
      }
      const result = Reflect.apply(fn,self,args);
      assert.deepEqual(events,expected,path);
      const first = bags[0].raw;
      if (compare) {
        const a = epoch(first), b = epoch(bags[1].raw);
        assert.equal(result,a < b ? -1 : a > b ? 1 : 0,path);
      } else if (rounding) {
        assert.equal(Object.getPrototypeOf(result),owner,path);
        assert.notEqual(result,self,path);
        assert.equal(result.timeZoneId,"UTC",path);
        assert.equal(first.smallestUnit,"nanoseconds",path);
        assert.equal(first.roundingMode,"halfExpand",path);
        const n = BigInt(first.roundingIncrement), x = self.epochNanoseconds;
        const tail = ((x % n) + n) % n;
        assert.equal(result.epochNanoseconds,x - tail + (2n*tail >= n ? n : 0n),path);
      } else if (method === "equals") {
        assert.equal(result,self.epochNanoseconds === epoch(first),path);
      } else {
        assert.ok(["next","previous"].includes(first.direction),path);
        assert.equal(result,null,path);
      }
      return result;
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls,1,path);
  assert.equal(comparisons.length,1,path);
  assert.equal(events.length,0,path);
}
