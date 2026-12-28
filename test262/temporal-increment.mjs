// Run only after the original, uninstrumented Script. Use a second
// fresh realm to test identity, evaluation order and the first failing
// option independently of the assertion helper.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const request = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(round|since|until)\/roundingincrement-(nan|out-of-range)\.js$/;

export const incrementPath = path => request.test(path);

const capture = new Script("({ Temporal, RangeError, Object, assert })");
const timeout = {timeout:1000};

export function observeIncrement(row,script,ctx) {
  const {path} = row;
  const [,type,op,reason] = request.exec(path);
  const { Temporal:T, RangeError:Range, Object:Obj, assert:helper } = capture.runInContext(ctx,timeout);
  const diff = op !== "round", duration = type === "Duration", nan = reason === "nan";
  const spread = duration && !nan;
  const numbers = nan ? [NaN] : [-Infinity,-1,0,...(spread ? [] : [0.9]),1e9+1,Infinity];
  const keys = diff ? [] : spread ? ["smallestUnit","relativeTo"] : ["smallestUnit"];
  const order = [...(diff || duration ? ["largestUnit"] : []),
    ...(duration ? ["relativeTo"] : []),"roundingIncrement"];
  const inputs = [], bags = new Set(), errors = new Set(), constructors = [];
  const proto = T[type].prototype;
  let count = 0, active = false, failed = false;
  for (const name of spread ? [type,"PlainDate"] : [type]) {
    const original = T[name];
    T[name] = new Proxy(original,{
      construct(target,args,receiver) {
        assert.equal(active,false,path);
        assert.equal(receiver,T[name],path);
        const value = Reflect.construct(target,args,receiver);
        assert.equal(Object.getPrototypeOf(value),original.prototype,path);
        constructors.push(name);
        inputs.push(value);
        return value;
      },
    });
  }
  const sequence = diff ? [type,type] : spread ? [type,"PlainDate"] : [type];
  helper.throws = new Proxy(helper.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],Range,path);
      assert.deepEqual(constructors,sequence,path);
      assert.ok(!active && count < numbers.length,path);
      active = true;
      failed = false;
      const value = Reflect.apply(fn,self,args);
      assert.ok(failed,path);
      active = false;
      count++;
      return value;
    },
  });
  proto[op] = new Proxy(proto[op],{
    apply(fn,self,args) {
      assert.ok(active && !failed,path);
      assert.equal(self,inputs[op === "since" ? 1 : 0],path);
      assert.equal(args.length,diff ? 2 : 1,path);
      if (diff) assert.equal(args[0],inputs[op === "since" ? 0 : 1],path);
      const bag = args.at(-1);
      assert.equal(Object.getPrototypeOf(bag),Obj.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),[...keys,"roundingIncrement"],path);
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      for (const key of Reflect.ownKeys(bag)) {
        const own = Reflect.getOwnPropertyDescriptor(bag,key);
        assert.ok("value" in own && own.writable && own.enumerable && own.configurable,path);
      }
      if (!diff) assert.equal(bag.smallestUnit,spread ? "years" : nan ? "second" : "nanoseconds",path);
      if (spread) assert.equal(bag.relativeTo,inputs[1],path);
      assert.equal(bag.roundingIncrement,numbers[count],path);
      const reads = [];
      args[args.length-1] = new Proxy(bag,{
        get(target,key,receiver) {
          reads.push(key);
          const v = Reflect.get(target,key,receiver);
          if (key === "largestUnit" || (key === "relativeTo" && !spread)) assert.equal(v,undefined,path);
          return v;
        },
      });
      try { Reflect.apply(fn,self,args); }
      catch (error) {
        assert.deepEqual(reads,order,path);
        assert.equal(Object.getPrototypeOf(error),Range.prototype,path);
        assert.equal(error.constructor,Range,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        failed = true;
        throw error;
      }
      assert.fail(path);
    },
  });
  assert.equal(script.runInContext(ctx,timeout),undefined,path);
  assert.deepEqual(constructors,sequence,path);
  assert.equal(count,numbers.length,path);
  assert.equal(errors.size,count,path);
  assert.equal(bags.size,count,path);
  assert.equal(active,false,path);
}
