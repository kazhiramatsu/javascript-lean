import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(add|subtract)\/options-read-before-algorithmic-validation\.js$/;
export function shiftErrorSite(path) {
  const match = shape.exec(path);
  if (match) return {family:match[1],method:match[2],profile:"temporalShiftError",features:["Temporal"]};
}

// Keep the first execution pristine. In this realm the original helpers
// perform all conversions, and we inspect the log before rethrowing.
export function observeShiftError({path},script,ctx) {
  const {family,method} = shiftErrorSite(path);
  const zoned = family === "ZonedDateTime", ym = family === "PlainYearMonth";
  const count = ym || zoned ? 2 : 1;
  const lookup = name => new Script(name).runInContext(ctx,{timeout:1000});
  const {Temporal:T,TemporalHelpers:H,assert:A,RangeError:R,Array:Arr} =
    lookup("({Temporal,TemporalHelpers,assert,RangeError,Array})");
  const C = T[family], D = T.Duration;
  const trace = ["get options.overflow","get options.overflow.toString","call options.overflow.toString"];
  const receivers = [], operands = [], caught = new Set();
  let log, proxy, labels, compared = 0, cleared = 0;
  H.propertyBagObserver = new Proxy(H.propertyBagObserver,{
    apply(fn,self,args) {
      assert.equal(self,H,path);
      assert.equal(proxy,undefined,path);
      assert.equal(args.length,3,path);
      assert.equal(args[2],"options",path);
      log = args[0];
      assert.equal(Object.getPrototypeOf(log),Arr.prototype,path);
      assert.equal(log.length,0,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["overflow"],path);
      assert.equal(args[1].overflow,ym || family === "PlainDateTime" ? "constrain" : "reject",path);
      proxy = Reflect.apply(fn,self,args);
      assert.notEqual(proxy,args[1],path);
      return proxy;
    }
  });
  for (const [name,list] of [[family,receivers],["Duration",operands]]) {
    T[name] = new Proxy(T[name],{
      construct(fn,args,target) {
        assert.equal(target,T[name],path);
        assert.equal(log.length,0,path);
        assert.equal(cleared,compared,path);
        const result = Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(result),fn.prototype,path);
        assert.ok(!list.includes(result),path);
        if (name==="Duration" && zoned && compared) {
          assert.equal(args[6],Number.MAX_SAFE_INTEGER,path);
          assert.equal(result.seconds,args[6],path);
        }
        list.push(result);
        return result;
      }
    });
  }
  for (const op of ["add","subtract"]) {
    C.prototype[op] = new Proxy(C.prototype[op],{
      apply(fn,self,args) {
        assert.equal(op,ym && compared ? "add" : method,path);
        assert.equal(self,receivers[ym ? compared : 0],path);
        assert.equal(Object.getPrototypeOf(self),C.prototype,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],operands[compared],path);
        assert.equal(Object.getPrototypeOf(args[0]),D.prototype,path);
        assert.equal(args[1],proxy,path);
        assert.equal(log.length,0,path);
        let failure;
        try { Reflect.apply(fn,self,args); } catch (e) { failure = e; }
        assert.ok(failure instanceof R && failure.constructor===R,path);
        assert.ok(!caught.has(failure),path);
        caught.add(failure);
        assert.deepEqual([...log],trace,path);
        throw failure;
      }
    });
  }
  A.compareArray = new Proxy(A.compareArray,{
    apply(fn,self,args) {
      assert.equal(caught.size,compared+1,path);
      assert.equal(args[0],log,path);
      if (!compared) labels = args[1];
      assert.equal(args[1],labels,path);
      assert.notEqual(log,labels,path);
      assert.deepEqual([...log],trace,path);
      assert.deepEqual([...labels],trace,path);
      compared++;
      return Reflect.apply(fn,self,args);
    }
  });
  Arr.prototype.splice = new Proxy(Arr.prototype.splice,{
    apply(fn,self,args) {
      if (self!==log) return Reflect.apply(fn,self,args);
      assert.equal(compared,1,path);
      assert.deepEqual([...args],[0],path);
      const removed = Reflect.apply(fn,self,args);
      assert.notEqual(removed,log,path);
      assert.deepEqual([...removed],trace,path);
      assert.deepEqual(Reflect.ownKeys(log),["length"],path);
      assert.equal(log.length,0,path);
      cleared++;
      return removed;
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([caught.size,compared,cleared,receivers.length,operands.length],
    [count,count,count-1,ym?2:1,count],path);
  assert.equal(lookup("actual"),log,path);
  assert.equal(lookup("expected"),labels,path);
  assert.equal(lookup("options"),proxy,path);
  assert.equal(lookup("instance"),receivers[0],path);
  if (ym) assert.equal(lookup("instance2"),receivers[1],path);
}
