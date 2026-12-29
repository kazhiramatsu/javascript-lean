// Repeat the unmodified Script in a fresh realm with a transparent
// method wrapper. Account for every read and invocation in the pinned
// helper, including the paths that must stop before the next option.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathShape = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainTime|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(round|since|until)\/(roundingmode|smallestunit|largestunit)-wrong-type\.js$/;
const initial = new Script("({Temporal, Object, RangeError, TypeError})");
const timeout = { timeout:1000 };

export function stringOptionPath(path) {
  const [,type,op,field] = pathShape.exec(path) ?? [];
  return !!type && (op !== "round" ||
    (field !== "largestunit" && !["PlainDate","PlainYearMonth"].includes(type)));
}

function traceConversion(input,log,path) {
  const proxy = new Proxy(input,{
    get(target,key,receiver) {
      assert.equal(proxy,receiver,path);
      log.push(typeof key === "symbol" ? key : "get " + key);
      const value = Reflect.get(target,key,receiver);
      if (typeof value !== "function") return value;
      return new Proxy(value,{
        apply(fn,self,args) {
          assert.equal(self,proxy,path);
          assert.equal(args.length,0,path);
          log.push("call " + key);
          return Reflect.apply(fn,self,args);
        },
      });
    },
  });
  return proxy;
}

export function observeStringOption(row,script,ctx) {
  const {path} = row;
  const [,type,op,option] = pathShape.exec(path);
  const field = {roundingmode:"roundingMode",smallestunit:"smallestUnit",largestunit:"largestUnit"}[option];
  const {Temporal:T,Object:Obj,RangeError:Range,TypeError:Type} = initial.runInContext(ctx,timeout);
  const proto = T[type].prototype, round = op === "round";
  const keys = [...(round ? [] : ["largestUnit"]),"roundingIncrement","roundingMode","smallestUnit"];
  const samples = [null,true,false,Symbol(),2,2n,{},{}];
  const bags = new Set(), errors = new Set();
  let receiver, other, index = 0;
  proto[op] = new Proxy(proto[op],{
    apply(native,self,args) {
      const n = index++;
      assert.ok(n < samples.length,path);
      assert.equal(args.length,round ? 1 : 2,path);
      if (!n) {
        receiver = self;
        assert.equal(Object.getPrototypeOf(self),proto,path);
        if (!round) {
          other = args[0];
          assert.notEqual(self,other,path);
          assert.equal(Object.getPrototypeOf(other),proto,path);
        }
      }
      assert.equal(self,receiver,path);
      if (!round) assert.equal(args[0],other,path);
      const bag = args.at(-1);
      assert.equal(Object.getPrototypeOf(bag),Obj.prototype,path);
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      assert.deepEqual(Reflect.ownKeys(bag),field === "roundingMode" ? ["smallestUnit",field] : [field],path);
      const value = bag[field];
      if (n === 3) assert.equal(typeof value,"symbol",path);
      else if (n < 6) assert.equal(value,samples[n],path);
      else {
        assert.equal(Object.getPrototypeOf(value),Obj.prototype,path);
        assert.deepEqual(Reflect.ownKeys(value),n === 6 ? [] : ["valueOf","toString"],path);
      }
      const log = [];
      args[args.length-1] = new Proxy(bag,{
        get(target,key,recv) {
          log.push(key);
          const v = Reflect.get(target,key,recv);
          return key === field && n >= 6 ? traceConversion(v,log,path) : v;
        },
      });
      const expected = keys.slice(0,keys.indexOf(field)+1);
      if (n >= 6) expected.push(Symbol.toPrimitive,"get toString","call toString");
      if (n === 6) expected.push(Symbol.toStringTag);
      if (n === 7) {
        expected.push(...keys.slice(keys.indexOf(field)+1));
        const result = Reflect.apply(native,self,args);
        assert.deepEqual(log,expected,path);
        assert.equal(Object.getPrototypeOf(result),round ? proto : T.Duration.prototype,path);
        return result;
      }
      try {
        Reflect.apply(native,self,args);
      } catch (err) {
        assert.deepEqual(log,expected,path);
        assert.equal(err.constructor,n === 3 ? Type : Range,path);
        assert.ok(!errors.has(err),path);
        errors.add(err);
        throw err;
      }
      assert.fail(path);
    },
  });
  script.runInContext(ctx,timeout);
  assert.deepEqual([index,errors.size,bags.size],[8,7,8],path);
}
