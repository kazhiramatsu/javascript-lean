// Run after the original Script, in a new realm. A separate forwarding
// object keeps the outer Proxy's invariant checks off the observed target.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const request = /^test\/built-ins\/Temporal\/(Instant|Duration|PlainTime|PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(add|subtract)\/order-of-operations\.js$/;
export function bagEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  return {family:hit[1],method:hit[2],features:["Temporal"],profile:"temporalBagEvents"};
}

const capture = new Script("({Temporal,TemporalHelpers,TypeError,Object,assert})");
const timeout = {timeout:1000};

export function monitorBags(ctx,path,{allowStandalone=false} = {}) {
  const {Temporal:T,TemporalHelpers:H,TypeError:Type,Object:Obj,assert:A} = capture.runInContext(ctx,timeout);
  const bags = [], wrappers = new Set(), events = [], comparisons = [], standalone = [];
  let log, current;
  H.toPrimitiveObserver = new Proxy(H.toPrimitiveObserver,{
    apply(fn,self,args) {
      let item = current;
      if (!item) {
        assert.ok(allowStandalone,path);
        assert.equal(args.length,3,path);
        assert.ok(Array.isArray(args[0]),path);
        log ??= args[0];
        item = {value:args[1],label:args[2]};
        standalone.push(item);
      }
      assert.ok(!item.wrapper,path);
      const {value,label} = item;
      assert.equal(args[0],log,path);
      assert.equal(args[1],value,path);
      assert.equal(args[2],label,path);
      const wrapped = Reflect.apply(fn,self,args);
      assert.ok(!wrappers.has(wrapped),path);
      wrappers.add(wrapped);
      item.wrapper = wrapped;
      for (const name of ["valueOf","toString"]) {
        const desc = Object.getOwnPropertyDescriptor(wrapped,name);
        Object.defineProperty(wrapped,name,{...desc,get() {
          assert.equal(this,wrapped,path);
          events.push("get " + label + "." + name);
          const callable = Reflect.apply(desc.get,this,[]);
          return new Proxy(callable,{
            apply(target,receiver,actual) {
              assert.equal(receiver,wrapped,path);
              assert.equal(actual.length,0,path);
              events.push("call " + label + "." + name);
              const result = Reflect.apply(target,receiver,actual);
              assert.equal(result,name === "valueOf" ? value : String(value),path);
              return result;
            },
          });
        }});
      }
      return wrapped;
    },
  });
  H.propertyBagObserver = new Proxy(H.propertyBagObserver,{
    apply(fn,self,args) {
      const [calls,raw,name,skip = []] = args;
      assert.ok(args.length === 3 || args.length === 4,path);
      assert.ok(Array.isArray(calls) && Array.isArray(skip),path);
      log ??= calls;
      assert.equal(log,calls,path);
      assert.equal(Object.getPrototypeOf(raw),Obj.prototype,path);
      const source = Reflect.apply(fn,self,args);
      assert.notEqual(source,raw,path);
      const proxy = new Proxy(Object.create(null),{
        get(_,key,receiver) {
          assert.equal(receiver,proxy,path);
          assert.equal(typeof key,"string",path);
          assert.equal(current,undefined,path);
          const label = name + "." + key;
          const value = Object.getOwnPropertyDescriptor(raw,key)?.value;
          current = {label,value};
          events.push("get " + label);
          try {
            const result = Reflect.get(source,key,source);
            if (value === undefined || (value !== null && typeof value === "object") || skip.includes(key)) {
              assert.equal(result,value,path);
              assert.equal(current.wrapper,undefined,path);
            } else {
              assert.ok(current.wrapper,path);
              assert.equal(result,current.wrapper,path);
            }
            return result;
          } finally {
            current = undefined;
          }
        },
        has() { assert.fail("unexpected has " + path); },
        ownKeys() { assert.fail("unexpected ownKeys " + path); },
        getOwnPropertyDescriptor() { assert.fail("unexpected descriptor " + path); },
      });
      bags.push({name,raw,skip,proxy});
      return proxy;
    },
  });
  A.compareArray = new Proxy(A.compareArray,{
    apply(fn,self,args) {
      assert.equal(args[0],log,path);
      assert.deepEqual(Array.from(log),events,path);
      assert.deepEqual(Array.from(args[1]),events,path);
      comparisons.push(events.splice(0));
      return Reflect.apply(fn,self,args);
    },
  });
  return {T,H,Type,A,bags,events,comparisons,wrappers,standalone,get log() { return log; }};
}

const durationKeys = ["days","hours","microseconds","milliseconds","minutes","months",
  "nanoseconds","seconds","weeks","years"];

export function expectedReads(bag,keys,hint) {
  const {name,raw,skip} = bag;
  return keys.flatMap(key => {
    const path = name + "." + key;
    const method = typeof hint === "string" ? hint : hint(key);
    const value = raw[key];
    return value === undefined || (value !== null && typeof value === "object") || skip.includes(key) ? ["get " + path] :
      ["get " + path,"get " + path + "." + method,"call " + path + "." + method];
  });
}

export function observeBagEvents(row,script,ctx) {
  const {path} = row, {family,method} = bagEventsSite(path);
  const observed = monitorBags(ctx,path);
  const {T,H,Type,A,bags,events,comparisons} = observed;
  const proto = T[family].prototype;
  const twice = !["Instant","Duration","PlainTime"].includes(family);
  let input, output, failure, calls = 0, checks = 0, resultChecks = 0;
  T[family] = new Proxy(T[family],{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,T[family],path);
      assert.equal(input,undefined,path);
      input = Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(input),proto,path);
      return input;
    },
  });
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(self,input,path);
      assert.equal(observed.log.length,0,path);
      assert.equal(events.length,0,path);
      assert.equal(bags.length,twice ? 2 : 1,path);
      assert.equal(args.length,bags.length,path);
      assert.equal(args[0],bags[0].proxy,path);
      const expected = expectedReads(bags[0],durationKeys,"valueOf");
      if (++calls === 2) {
        assert.ok(twice,path);
        assert.equal(args[1],null,path);
        try {
          return Reflect.apply(fn,self,args);
        } catch (e) {
          assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
          assert.deepEqual(events,expected,path);
          failure = e;
          throw e;
        }
      }
      assert.equal(calls,1,path);
      if (twice) {
        assert.equal(args[1],bags[1].proxy,path);
        expected.push(...expectedReads(bags[1],["overflow"],"toString"));
      }
      output = Reflect.apply(fn,self,args);
      assert.deepEqual(events,expected,path);
      assert.notEqual(output,input,path);
      assert.equal(Object.getPrototypeOf(output),proto,path);
      return output;
    },
  });
  A.throws = new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.ok(twice && !checks++,path);
      assert.equal(args[0],Type,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(failure,path);
      return result;
    },
  });
  const watch = (owner,key,time) => {
    owner[key] = new Proxy(owner[key],{
      apply(fn,self,args) {
        assert.equal(args[0],time ? output : output.epochNanoseconds,path);
        resultChecks++;
        return Reflect.apply(fn,self,args);
      },
    });
  };
  if (family === "PlainTime") watch(H,"assertPlainTime",true);
  if (family === "Instant") watch(A,"sameValue",false);
  script.runInContext(ctx,timeout);
  assert.equal(calls,twice ? 2 : 1,path);
  assert.equal(comparisons.length,calls,path);
  assert.equal(checks,Number(twice),path);
  assert.equal(resultChecks,Number(family === "PlainTime" || family === "Instant"),path);
  assert.equal(events.length,0,path);
  if (twice || family === "Duration") assert.equal(observed.log.length,0,path);
}
