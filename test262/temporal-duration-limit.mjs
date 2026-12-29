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
