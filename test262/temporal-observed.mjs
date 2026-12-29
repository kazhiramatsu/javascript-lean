// The original Script runs first, unchanged. In a separate realm check
// both the helper's own trace and the receivers of the hidden methods.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const request = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(round|since|until|toString)\/options-read-before-algorithmic-validation\.js$/;
export const observedPath = path => request.test(path);
const fieldRequest = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/(from|prototype\/with)\/options-read-before-algorithmic-validation\.js$/;
export const fieldOrderPath = path => fieldRequest.test(path);
const capture = new Script("({ Temporal, TemporalHelpers, RangeError, Object, assert })");
const timeout = {timeout:1000};

function fields(type,method) {
  if (method === "from" || method === "with")
    return type === "ZonedDateTime" ? ["disambiguation","offset","overflow"] : ["overflow"];
  if (method === "round") return ["roundingIncrement","roundingMode","smallestUnit"];
  if (method !== "toString") return ["largestUnit","roundingIncrement","roundingMode","smallestUnit"];
  const zone = type === "ZonedDateTime";
  return [...(zone || type === "PlainDateTime" ? ["calendarName"] : []),
    "fractionalSecondDigits",...(zone ? ["offset"] : []),"roundingMode","smallestUnit",
    ...(zone ? ["timeZoneName"] : type === "Instant" ? ["timeZone"] : [])];
}

export function observeOptions(row,script,ctx) {
  const {path} = row;
  const byFields = fieldOrderPath(path);
  const [,type,member] = (byFields ? fieldRequest : request).exec(path);
  const method = member === "prototype/with" ? "with" : member;
  const factory = method === "from";
  let argument;
  const {Temporal:T, TemporalHelpers:H, RangeError:Range, Object:Obj, assert:A} = capture.runInContext(ctx,timeout);
  const order = fields(type,method);
  const difference = method === "since" || method === "until";
  const expected = [];
  const wrapped = new Set();
  const conversions = [];
  let log, proxy, values, failure, compared = 0, checks = 0;
  const inputs = [];
  H.propertyBagObserver = new Proxy(H.propertyBagObserver,{
    apply(fn,self,args) {
      assert.equal(proxy,undefined,path);
      assert.equal(args.length,3,path);
      log = args[0];
      assert.ok(Array.isArray(log) && !log.length,path);
      assert.equal(Object.getPrototypeOf(args[1]),Obj.prototype,path);
      assert.equal(args[2],"options",path);
      assert.deepEqual(Reflect.ownKeys(args[1]).sort(),[...order].sort(),path);
      values = args[1];
      for (const k of order) {
        const v = args[1][k];
        expected.push("get options." + k);
        if (v === undefined) continue;
        const name = k === "roundingIncrement" ? "valueOf" : "toString";
        assert.equal(typeof v,name === "valueOf" ? "number" : "string",path);
        expected.push("get options." + k + "." + name,"call options." + k + "." + name);
      }
      proxy = Reflect.apply(fn,self,args);
      assert.notEqual(proxy,args[1],path);
      return proxy;
    },
  });
  H.toPrimitiveObserver = new Proxy(H.toPrimitiveObserver,{
    apply(fn,self,args) {
      assert.equal(args[0],log,path);
      const obj = Reflect.apply(fn,self,args);
      assert.ok(!wrapped.has(obj),path);
      wrapped.add(obj);
      const [,value,field] = args;
      for (const name of ["toString","valueOf"]) {
        const desc = Object.getOwnPropertyDescriptor(obj,name);
        Object.defineProperty(obj,name,{ ...desc, get() {
          assert.equal(this,obj,path);
          conversions.push("get " + field + "." + name);
          const method = Reflect.apply(desc.get,this,[]);
          return new Proxy(method,{
            apply(target,receiver,actual) {
              assert.equal(receiver,obj,path);
              assert.equal(actual.length,0,path);
              conversions.push("call " + field + "." + name);
              const result = Reflect.apply(target,receiver,actual);
              assert.equal(result,value,path);
              return result;
            },
          });
        } });
      }
      return obj;
    },
  });
  const proto = T[type].prototype;
  T[type] = new Proxy(T[type],{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,T[type],path);
      assert.ok(proxy,path);
      const result = Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(result),proto,path);
      inputs.push(result);
      return result;
    },
  });
  const holder = factory ? T[type] : proto;
  const original = holder[method];
  holder[method] = new Proxy(original,{
    apply(fn,self,args) {
      assert.equal(inputs.length,factory ? 0 : difference ? 2 : 1,path);
      assert.equal(self,factory ? T[type] : inputs[0],path);
      assert.equal(args.length,byFields ? 2 : inputs.length,path);
      if (byFields) {
        argument = args[0];
        assert.equal(Object.getPrototypeOf(argument),Obj.prototype,path);
      }
      if (difference) assert.equal(args[0],inputs[1],path);
      assert.equal(args.at(-1),proxy,path);
      assert.equal(log.length,0,path);
      assert.equal(failure,undefined,path);
      try { return Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),Range.prototype,path);
        assert.deepEqual(Array.from(log),expected,path);
        assert.deepEqual(conversions,expected.filter(s=>s.split(".").length === 3),path);
        assert.equal(wrapped.size*2,conversions.length,path);
        failure = e;
        throw e;
      }
    },
  });
  A.throws = new Proxy(A.throws,{
    apply(fn,self,args) {
      assert.equal(checks++,0,path);
      assert.equal(args[0],Range,path);
      const result = Reflect.apply(fn,self,args);
      assert.ok(failure,path);
      return result;
    },
  });
  A.compareArray = new Proxy(A.compareArray,{
    apply(fn,self,args) {
      assert.equal(compared++,0,path);
      assert.ok(failure,path);
      assert.equal(args[0],log,path);
      assert.notEqual(args[1],log,path);
      assert.deepEqual(Array.from(args[1]),expected,path);
      return Reflect.apply(fn,self,args);
    },
  });
  script.runInContext(ctx,timeout);
  assert.deepEqual([checks,compared],[1,1],path);
  if (byFields) {
    const run = (fields,options) => Reflect.apply(original,factory ? T[type] : inputs[0],[fields,options]);
    const valid = type === "PlainTime" ? {hour:23} : {...argument,monthCode:"M08"};
    assert.equal(Object.getPrototypeOf(run(valid,values)),proto,path);
    const marker = new Error("reading the options");
    const trap = new Proxy(values,{get(){ throw marker; }});
    assert.throws(()=>run(argument,trap),e=>e===marker,path);
    if (type === "PlainTime") {
      assert.equal(values.overflow,"reject",path);
      assert.equal(run(argument,{...values,overflow:"constrain"}).hour,23,path);
    } else {
      assert.throws(()=>run({...argument,monthCode:"M00"},trap),Range,path);
      assert.throws(()=>run({...argument,monthCode:"M13"},trap),e=>e===marker,path);
      assert.throws(()=>run({...argument,monthCode:"M13"},values),Range,path);
    }
  }
  // The last independent option and the later unit check can both
  // produce RangeError. Change one value at a time on fresh bags.
  if (type === "ZonedDateTime" && method === "toString") {
    assert.deepEqual([values.timeZoneName,values.smallestUnit],["always","month"],path);
    const run = (timeZoneName,smallestUnit) =>
      Reflect.apply(original,inputs[0],[{...values,timeZoneName,smallestUnit}]);
    assert.throws(()=>run("always","second"),Range,path);
    assert.throws(()=>run("auto","month"),Range,path);
    assert.equal(typeof run("auto","second"),"string",path);
  }
}
