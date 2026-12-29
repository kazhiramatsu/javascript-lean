import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|compare|prototype\/(?:add|subtract))\/argument-duration-out-of-range\.js$/;
const fields = ["days","hours","microseconds","milliseconds","minutes","months","nanoseconds","seconds","weeks","years"];
const table = new Script("cases"), binding = new Script("instance"), range = new Script("RangeError");
const read = (s,ctx) => s.runInContext(ctx,{timeout:1000});

export function durationLimitSite(path) {
  const match = shape.exec(path);
  if (!match) return;
  const family = match[1], member = match[2].includes("/");
  if (!member && family !== "Duration") return;
  const op = match[2].split("/").at(-1);
  const size = op === "from" ? 48 : family === "PlainYearMonth" ? 12 :
    member && family === "Duration" ? 34 : 46;
  return {family,op,member,size};
}

// Preserve one unmodified run. In an independent realm, witness the two
// destructured positions, the optional second comparison, and every get
// on a duration-like bag. Even overflowing fields must not skip a later
// read when all of them are integral.
export function observeDurationLimit(row,script,original,ctx) {
  const path = row.path, {family,op,member,size} = durationLimitSite(path);
  const data = read(table,original), Range = read(range,ctx);
  const ctor = ctx.Temporal[family], owner = member ? ctor.prototype : ctor;
  const times = op === "compare" ? 2 : 1;
  const errors = new Set(), others = new Set(), pairs = new Set(), bags = new Set();
  assert.equal(data.length,size,path);
  let rows, receiver, count = 0;
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    assert.equal(errors.size,count,path);
    assert.ok(count < times*size,path);
    if (member) {
      receiver ??= self;
      assert.equal(receiver,self,path);
      assert.equal(Object.getPrototypeOf(self),owner,path);
    } else assert.equal(self,ctor,path);
    const index = Math.floor(count/times), at = count%times;
    const pair = rows[index], [value,label] = pair;
    assert.equal(pair.length,2,path);
    assert.equal(label,data[index][1],path);
    assert.equal(args.length,times,path);
    assert.equal(args[at],value,path);
    if (at === 0) {
      assert.ok(!pairs.has(pair),path);
      pairs.add(pair);
    }
    if (times === 2) {
      const other = args[1-at];
      assert.equal(Object.getPrototypeOf(other),ctor.prototype,path);
      assert.ok(!others.has(other),path);
      others.add(other);
      assert.equal(other.blank,true,path);
    }
    const keys = [], forward = args.slice();
    if (typeof value === "string") {
      assert.equal(value,data[index][0],path);
    } else {
      if (at === 0) {
        assert.ok(!bags.has(value),path);
        bags.add(value);
      }
      assert.deepEqual(Object.entries(value),Object.entries(data[index][0]),path);
      forward[at] = new Proxy(value,{get(target,key,receiver) {
        keys.push(key);
        return Reflect.get(target,key,receiver);
      }});
    }
    try {
      Reflect.apply(fn,self,forward);
    } catch (err) {
      assert.equal(err.constructor,Range,path);
      assert.equal(Object.getPrototypeOf(err),Range.prototype,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      assert.deepEqual(keys,typeof value === "string" ? [] : fields,path);
      throw err;
    }
    assert.fail(path);
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    rows ??= read(table,ctx);
    assert.equal(rows.length,size,path);
    assert.equal(args[0],Range,path);
    const suffix = times === 1 ? "" : count%2 ? " (second argument)" : " (first argument)";
    assert.equal(args[2],rows[Math.floor(count/times)][1]+" is out of range"+suffix,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(errors.size,++count,path);
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(count,size*times,path);
  assert.equal(pairs.size,size,path);
  assert.equal(others.size,times === 2 ? count : 0,path);
  if (member) assert.equal(receiver,read(binding,ctx),path);
}

export const wideDuration = "test/built-ins/Temporal/Duration/from/argument-duration-out-of-range.js";
export const wideFailure = "string with days = 2^64 - 1 is out of range Expected a RangeError to be thrown but no exception was thrown at all";

export function validateWideDuration(row,profile) {
  assert.equal(profile,"temporalDurationLimit");
  assert.equal(row.path,wideDuration);
  assert.equal(row.sha256,"2b10590738cfa4862ae8bae10ab7efdd7a160a797d0a87c5f2802661e5463f96");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Temporal"],[],["assert.js","sta.js"]]);
}

export function observeWideDuration(row,script,ctx,probe) {
  const proto = read(new Script("Test262Error.prototype"),ctx);
  assert.throws(() => script.runInContext(ctx,{timeout:2000}),error =>
    Object.getPrototypeOf(error) === proto && error.message === wideFailure);
  const cases = read(table,ctx);
  assert.equal(cases.length,48,row.path);
  const pair = cases.find(([value]) => value === "P18446744073709551615D");
  assert.equal(pair[1],"string with days = 2^64 - 1",row.path);
  // Pin the actual defect separately. A different harness error with a
  // matching message or an unavailable constructor cannot stand in for it.
  const Duration = probe.Temporal.Duration, Range = read(range,probe);
  const result = Duration.from(pair[0]);
  assert.equal(Object.getPrototypeOf(result),Duration.prototype,row.path);
  assert.throws(() => Duration.from("P104249991375D"),error =>
    Object.getPrototypeOf(error) === Range.prototype);
}
