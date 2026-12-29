import assert from "node:assert/strict";
import { Script } from "node:vm";

const site = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth)\/(from|prototype\/(?:add|subtract|with))\/(negative-)?infinity-throws-rangeerror\.js$/;
const names = ["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const ordered = names.toSorted();
const overflow = ["constrain","reject"];
const slots = new Script("({fields,calls,obj})"), current = new Script("() => calls");
const options = new Script("overflows"), instance = new Script("instance"), range = new Script("RangeError");
const read = (s,ctx) => s.runInContext(ctx,{timeout:1000});

export function durationInfinitySite(path) {
  const found = site.exec(path);
  if (!found) return;
  const [,family,method,negative] = found;
  const op = method.split("/").at(-1);
  if ((op === "from" || op === "with") && family !== "Duration") return;
  if (op === "from" && negative) return;
  return {family,op,n:negative ? -Infinity : Infinity};
}

// The original realm has already run the unchanged script. Instrument the
// second realm to inspect the order and stopping point of the field reads.
// Forward each actual valueOf call exactly once, with its original receiver.
export function observeDurationInfinity(row,script,original,ctx) {
  const path = row.path, {family,op,n} = durationInfinitySite(path);
  const fields = family === "Instant" ? names.slice(4) : names;
  const nested = family.startsWith("Plain");
  const size = fields.length * (nested ? overflow.length : 1);
  const ctor = ctx.Temporal[family], member = op !== "from";
  const owner = member ? ctor.prototype : ctor, Range = read(range,ctx);
  const errors = new Set(), fresh = new Set();
  const inspect = realm => {
    const state = read(slots,realm);
    assert.deepEqual(Array.from(state.fields),fields,path);
    if (nested) assert.deepEqual(Array.from(read(options,realm)),overflow,path);
    assert.equal(state.calls,1,path);
    assert.deepEqual(Reflect.ownKeys(state.obj),["valueOf"],path);
    return state.obj;
  };
  inspect(original);
  let receiver, shared, counter, hook;
  let count = 0, conversions = 0, checks = 0;
  owner[op] = new Proxy(owner[op],{apply(fn,self,args) {
    assert.equal(errors.size,count,path);
    assert.ok(count < 2 * size,path);
    receiver ??= self;
    assert.equal(receiver,self,path);
    if (member) assert.equal(Object.getPrototypeOf(self),owner,path);
    else assert.equal(self,ctor,path);
    assert.equal(args.length,nested ? 2 : 1,path);
    const key = fields[count % fields.length], reads = [];
    const [bag,opts] = args;
    for (const arg of args) {
      assert.ok(!fresh.has(arg),path);
      fresh.add(arg);
    }
    assert.deepEqual(Reflect.ownKeys(bag),[key],path);
    if (count < size) {
      assert.equal(bag[key],n,path);
    } else {
      if (count === size) {
        shared = read(slots,ctx).obj;
        counter = read(current,ctx);
        assert.deepEqual(Reflect.ownKeys(shared),["valueOf"],path);
        hook = new Proxy(shared.valueOf,{apply(method,that,actuals) {
          assert.equal(that,shared,path);
          assert.equal(actuals.length,0,path);
          assert.equal(conversions,count-size,path);
          assert.equal(counter(),0,path);
          const value = Reflect.apply(method,that,actuals);
          assert.equal(value,n,path);
          assert.equal(counter(),1,path);
          ++conversions;
          return value;
        }});
        shared.valueOf = hook;
      }
      assert.equal(bag[key],shared,path);
      assert.equal(shared.valueOf,hook,path);
      assert.equal(counter(),0,path);
    }
    const observed = [new Proxy(bag,{get(target,k,receiver) {
      reads.push(k);
      return Reflect.get(target,k,receiver);
    }})];
    if (nested) {
      assert.deepEqual(Reflect.ownKeys(opts),["overflow"],path);
      assert.equal(opts.overflow,overflow[Math.floor((count % size)/fields.length)],path);
      observed.push(new Proxy(opts,{get() { assert.fail(path); }}));
    }
    try {
      Reflect.apply(fn,self,observed);
    } catch (err) {
      assert.equal(err.constructor,Range,path);
      assert.equal(Object.getPrototypeOf(err),Range.prototype,path);
      assert.ok(!errors.has(err),path);
      errors.add(err);
      assert.deepEqual(reads,ordered.slice(0,ordered.indexOf(key)+1),path);
      assert.equal(conversions,Math.max(0,count+1-size),path);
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
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(count,size+(++checks),path);
    assert.equal(args[0],1,path);
    assert.equal(args[1],1,path);
    return Reflect.apply(fn,self,args);
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(inspect(ctx),shared,path);
  assert.equal(count,2*size,path);
  assert.equal(checks,size,path);
  assert.equal(conversions,size,path);
  if (member) assert.equal(receiver,read(instance,ctx),path);
}
