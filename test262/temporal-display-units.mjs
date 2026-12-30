import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/toString\/smallestunit-valid-units\.js$/;
export function displayUnitsSite(path) {
  const match = shape.exec(path);
  if (match) return {family:match[1],features:["Temporal"],profile:"temporalDisplayUnits"};
}

export function observeDisplayUnits({path},script,ctx) {
  const {family} = displayUnitsSite(path);
  const lookup = expr => new Script(expr).runInContext(ctx,{timeout:1000});
  const {Temporal:T,assert:A,RangeError:R,Object:O} = lookup("({Temporal,assert,RangeError,Object})");
  const proto = T[family].prototype, duration = family==="Duration";
  const good = duration ? ["seconds","milliseconds","microseconds","nanoseconds"] :
    ["minute","second","millisecond","microsecond","nanosecond"];
  const bad = ["era","year","month","week","day","hour",...(duration?["minute"]:[])];
  const all = [...good,...good,...bad];
  const instances = [], options = new Set(), caught = new Set();
  let calls = 0, passed = 0, pending;
  T[family] = new Proxy(T[family],{
    construct(fn,args,target) {
      assert.equal(fn.prototype,proto,path);
      assert.equal(calls,instances.length*good.length,path);
      assert.equal(passed,calls,path);
      const out = Reflect.construct(fn,args,target);
      assert.ok(!instances.includes(out),path);
      assert.equal(Object.getPrototypeOf(out),proto,path);
      instances.push(out);
      return out;
    }
  });
  proto.toString = new Proxy(proto.toString,{
    apply(fn,self,args) {
      const i = calls++;
      const success = i<2*good.length;
      assert.equal(self,instances[success && i>=good.length ? 1 : 0],path);
      assert.equal(pending,undefined,path);
      assert.equal(args.length,1,path);
      const [opt] = args;
      assert.ok(!options.has(opt),path);
      options.add(opt);
      assert.equal(Object.getPrototypeOf(opt),O.prototype,path);
      assert.deepEqual(Reflect.ownKeys(opt),["smallestUnit"],path);
      assert.equal(opt.smallestUnit,all[i],path);
      if (success) {
        pending = Reflect.apply(fn,self,args);
        assert.equal(typeof pending,"string",path);
        return pending;
      }
      let err;
      try { Reflect.apply(fn,self,args); } catch (e) { err = e; }
      assert.ok(err instanceof R && err.constructor === R && !caught.has(err),path);
      caught.add(err);
      throw err;
    }
  });
  A.sameValue = new Proxy(A.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(typeof pending,"string",path);
      assert.equal(args[0],pending,path);
      assert.equal(args[1],pending,path);
      assert.ok(args[2].endsWith(' with smallestUnit "' + all[passed] + '"'),path);
      const out = Reflect.apply(fn,self,args);
      pending = undefined;
      passed++;
      return out;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.deepEqual([calls,passed,caught.size,options.size,instances.length],
    [all.length,2*good.length,bad.length,all.length,2],path);
  assert.equal(instances[0],lookup(({Duration:"duration",Instant:"instant",PlainTime:"time"})[family] ?? "datetime"),path);
  assert.deepEqual([...lookup("notValid")],bad,path);
}
