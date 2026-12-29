import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/(?:add|subtract|with))\/non-integer-throws-rangeerror\.js$/;
const fields = ["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const order = fields.toSorted();
const table = new Script("fields"), binding = new Script("instance"), range = new Script("RangeError");
const read = (s,ctx) => s.runInContext(ctx,{timeout:1000});

export function fractionalFieldSite(path) {
  const m = shape.exec(path);
  if (!m) return;
  const family = m[1], op = m[2].split("/").at(-1);
  if (family !== "Duration" && (op === "from" || op === "with")) return;
  return {family,op};
}

// Rejecting a finite non-integral field must stop the ordered property
// walk at that very key, even when another field would also be invalid.
export function observeFractionalFields(row,script,original,ctx) {
  const path = row.path, {family,op} = fractionalFieldSite(path);
  assert.deepEqual(Array.from(read(table,original)),fields,path);
  const ctor = ctx.Temporal[family], member = op !== "from";
  const owner = member ? ctor.prototype : ctor, Range = read(range,ctx);
  let receiver, count = 0;
  const bags = new Set(), errors = new Set();
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    receiver ??= self;
    assert.equal(receiver,self,path);
    if (member) assert.equal(Object.getPrototypeOf(self),owner,path);
    else assert.equal(self,ctor,path);
    assert.equal(args.length,1,path);
    const bag = args[0], field = fields[Math.floor(count/2)], reads = [];
    assert.equal(errors.size,count,path);
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    assert.deepEqual(Reflect.ownKeys(bag),[field],path);
    assert.equal(bag[field],count % 2 ? -1.5 : 1.5,path);
    const proxy = new Proxy(bag,{get(target,key,receiver) {
      reads.push(key);
      return Reflect.get(target,key,receiver);
    }});
    try {
      Reflect.apply(fn,self,[proxy]);
    } catch (err) {
      assert.equal(err.constructor,Range,path);
      assert.equal(Object.getPrototypeOf(err),Range.prototype,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      assert.deepEqual(reads,order.slice(0,order.indexOf(field)+1),path);
      throw err;
    }
    assert.fail(path);
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(args[0],Range,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(errors.size,++count,path);
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.deepEqual(Array.from(read(table,ctx)),fields,path);
  assert.equal(count,fields.length*2,path);
  if (member) assert.equal(receiver,read(binding,ctx),path);
}
