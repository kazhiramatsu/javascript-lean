// The unmodified script runs first. Use a separate realm for the conversion
// trace so an observer installed here cannot affect that execution.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const site = /^test\/built-ins\/Temporal\/(Duration|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth)\/(negative-)?infinity-throws-rangeerror\.js$/;
export function constructorInfinitySite(path) {
  if (site.test(path)) return {profile:"temporalConstructorInfinity", features:["Temporal"]};
}

const capture = new Script("({Temporal, TemporalHelpers, RangeError, assert})");
const timeout = {timeout:1500};

export function observeConstructorInfinity({path},script,ctx) {
  const [,family,negative] = site.exec(path);
  const limit = negative ? -Infinity : Infinity;
  const {Temporal:T,TemporalHelpers:H,RangeError:R,assert:A} = capture.runInContext(ctx,timeout);
  const width = {Duration:10,PlainDate:3,PlainDateTime:9,PlainMonthDay:4,PlainTime:6,PlainYearMonth:4}[family];
  const calendar = family === "PlainMonthDay" || family === "PlainYearMonth";
  const order = Array.from({length:width},(_,i)=>i).filter(i=>!calendar || i !== 2);
  const logs = new Set(), errors = new Set(), objects = new Set();
  let made = [], events = [], direct = 0, compared = 0, pending;

  H.toPrimitiveObserver = new Proxy(H.toPrimitiveObserver,{
    apply(fn,self,args) {
      const [log,number,name] = args;
      assert.equal(self,H,path);
      assert.equal(args.length,3,path);
      assert.ok(Array.isArray(log) && !log.length,path);
      assert.equal(typeof name,"string",path);
      assert.equal(direct,order.length,path);
      assert.equal(pending,undefined,path);
      if (made.length) assert.equal(log,made[0].log,path);
      else {
        assert.ok(!logs.has(log),path);
        logs.add(log);
      }
      const obj = Reflect.apply(fn,self,args);
      assert.ok(!objects.has(obj),path);
      objects.add(obj);
      const desc = Object.getOwnPropertyDescriptor(obj,"valueOf");
      Object.defineProperty(obj,"valueOf",{...desc,get() {
        assert.equal(this,obj,path);
        const valueOf = Reflect.apply(desc.get,this,[]);
        events.push("get " + name + ".valueOf");
        return new Proxy(valueOf,{
          apply(method,receiver,params) {
            assert.equal(receiver,obj,path);
            assert.equal(params.length,0,path);
            events.push("call " + name + ".valueOf");
            const value = Reflect.apply(method,receiver,params);
            assert.equal(value,number,path);
            return value;
          }
        });
      }});
      made.push({obj,log,number,name});
      return obj;
    }
  });
  T[family] = new Proxy(T[family],{
    construct(fn,args,target) {
      assert.equal(target,T[family],path);
      assert.equal(pending,undefined,path);
      const monitored = made.length !== 0;
      const index = order[monitored ? compared : direct];
      assert.ok(index < args.length && args.length <= width,path);
      let cursor = 0;
      const expected = [];
      for (const [i,x] of args.entries()) {
        if (calendar && i === 2) {
          assert.equal(x,"iso8601",path);
          continue;
        }
        const entry = monitored ? made[cursor++] : undefined;
        if (monitored) {
          assert.equal(x,entry.obj,path);
          if (i <= index) expected.push("get " + entry.name + ".valueOf","call " + entry.name + ".valueOf");
        }
        const n = monitored ? entry.number : x;
        if (i === index) assert.equal(n,limit,path);
        else assert.ok(Number.isSafeInteger(n),path);
      }
      assert.equal(cursor,made.length,path);
      assert.deepEqual(events,[],path);
      let error;
      try { Reflect.construct(fn,args,target); } catch (e) { error = e; }
      assert.ok(error instanceof R && error.constructor === R && !errors.has(error),path);
      errors.add(error);
      assert.deepEqual(events,expected,path);
      if (monitored) {
        assert.deepEqual([...made[0].log],expected,path);
        pending = {log:made[0].log,expected};
      } else direct++;
      throw error;
    }
  });
  A.compareArray = new Proxy(A.compareArray,{
    apply(fn,self,args) {
      assert.equal(args[0],pending.log,path);
      assert.notEqual(args[1],pending.log,path);
      assert.deepEqual([...args[1]],pending.expected,path);
      assert.deepEqual(events,pending.expected,path);
      const result = Reflect.apply(fn,self,args);
      made = [];
      events = [];
      pending = undefined;
      compared++;
      return result;
    }
  });
  assert.equal(script.runInContext(ctx,timeout),undefined,path);
  assert.deepEqual([direct,compared,logs.size,errors.size,made.length,pending],
    [order.length,order.length,order.length,2*order.length,0,undefined],path);
}
