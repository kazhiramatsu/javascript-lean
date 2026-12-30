import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(PlainTime|PlainDate|PlainDateTime|ZonedDateTime)\/(prototype\/)?(\w+)\/plaintime-propertybag-no-time-units\.js$/;
const clock = ["hour","microsecond","millisecond","minute","nanosecond","second"];

export function timeRetrySite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  const compare = method === "compare", factory = compare || method === "from";
  if (factory === !!proto) return;
  const wrapped = method === "toZonedDateTime";
  if (family === "PlainTime" ? !(factory || ["since","until","equals"].includes(method))
    : family === "PlainDate" ? !(wrapped || method === "toPlainDateTime")
    : method !== "withPlainTime") return;
  const helper = ["from","since","until","toPlainDateTime"].includes(method) ||
    (family === "PlainDateTime" && method === "withPlainTime");
  return { family, method, wrapped, compare, factory, features:["Temporal"],
    profile:helper ? "temporalTimeRetryHelper" : "temporalTimeRetry" };
}

// The same ordinary object is retried after a write. A proxy in a second
// execution records only the reads performed by the built-in on that bag.
export function observeTimeRetry({path},script,ctx) {
  const {family,method,wrapped,compare,factory} = timeRetrySite(path);
  const ctor = ctx.Temporal[family];
  let first, proxy, active = false, assertions = 0, calls = 0;
  const reads = [];
  wrap(ctx.assert,"throws",(fn,self,args) => {
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(calls,0,path);
    assert.equal(assertions++,0,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(calls,1,path);
    return result;
  });
  wrap(factory ? ctor : ctor.prototype,method,(fn,self,args) => {
    const attempt = calls++;
    assert.ok(attempt < 2,path);
    assert.equal(active,attempt === 0,path);
    if (factory) assert.equal(self,ctor,path);
    else assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
    assert.equal(args.length,compare ? 2 : 1,path);
    const [input,peer] = args;
    if (compare) assert.equal(Object.getPrototypeOf(peer),ctx.Temporal.PlainTime.prototype,path);
    if (wrapped) {
      assert.deepEqual(Reflect.ownKeys(input),["plainTime","timeZone"],path);
      assert.equal(input.timeZone,"UTC",path);
    }
    const bag = wrapped ? input.plainTime : input;
    assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(bag),attempt ? ["minute"] : [],path);
    if (!attempt) {
      first = {self,bag,peer,input};
      proxy = new Proxy(bag,{get(obj,key,receiver) {
        reads.push(key);
        return Reflect.get(obj,key,receiver);
      }});
    } else {
      assert.equal(self,first.self,path);
      assert.equal(bag,first.bag,path);
      if (compare) assert.notEqual(peer,first.peer,path);
      if (wrapped) assert.notEqual(input,first.input,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(bag,"minute"),
        { value:30, writable:true, enumerable:true, configurable:true },path);
    }
    const before = Object.getOwnPropertyDescriptors(bag);
    const passed = wrapped ? [{plainTime:proxy,timeZone:"UTC"}] : compare ? [proxy,peer] : [proxy];
    reads.length = 0;
    try {
      const out = Reflect.apply(fn,self,passed);
      assert.equal(attempt,1,path);
      return out;
    } catch (error) {
      assert.equal(attempt,0,path);
      assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
      assert.equal(error.constructor,ctx.TypeError,path);
      throw error;
    } finally {
      assert.deepEqual(reads,clock,path);
      assert.deepEqual(Object.getOwnPropertyDescriptors(bag),before,path);
    }
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(assertions,1,path);
  assert.equal(calls,2,path);
}
