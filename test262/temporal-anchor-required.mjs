import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { relativeEnvironment } from "./temporal-relative-calendar.mjs";

const root = "test/built-ins/Temporal/Duration/prototype/round/relativeto-required-";
const names = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];

export function anchorRequiredSite(path) {
  const high = path === root+"for-rounding-durations-with-calendar-units.js";
  if (high || path === root+"to-round-calendar-units.js")
    return {high,profile:"temporalAnchorRequired",features:["Temporal"]};
}

// The unchanged Script ran first. Only instrument the independent replay.
// A primitive shorthand has no caller-visible object on which to trap Get.
export function observeAnchorRequired({path},script,ctx) {
  const {high} = anchorRequiredSite(path);
  const {D,H,R,O} = relativeEnvironment(ctx);
  const attempts = high ? names.length : 6;
  const values = names.map((_,i)=>high || i >= 3 ? 5 : 0);
  const key = high ? "largestUnit" : "smallestUnit";
  const bags = new Set(), errors = new Set();
  let index = 0, receiver, inside = false, caught;
  wrap(D.prototype,"round",(fn,self,args)=>{
    assert.ok(inside && !caught && index < attempts,path);
    if (!index) receiver = self;
    assert.equal(self,receiver,path);
    assert.equal(Object.getPrototypeOf(self),D.prototype,path);
    assert.deepEqual(names.map(k=>self[k]),values,path);
    assert.equal(args.length,1,path);
    const unit = names[high ? index : index%3], short = !high && index < 3;
    let param = args[0];
    const reads = [];
    if (short) {
      assert.equal(param,unit,path);
    } else {
      assert.equal(Object.getPrototypeOf(param),O,path);
      assert.ok(!bags.has(param),path);
      bags.add(param);
      assert.deepEqual(Reflect.ownKeys(param),[key],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(param,key),
        {value:unit,writable:true,enumerable:true,configurable:true},path);
      param = new Proxy(param,{get(target,k,holder) {
        reads.push(k);
        const v = Reflect.get(target,k,holder);
        assert.equal(v,k === key ? unit : undefined,path);
        return v;
      }});
    }
    try { Reflect.apply(fn,self,[param]); }
    catch (e) {
      assert.deepEqual(reads,short ? [] :
        ["largestUnit","relativeTo","roundingIncrement","roundingMode","smallestUnit"],path);
      assert.equal(Object.getPrototypeOf(e),R.prototype,path);
      assert.equal(e.constructor,R,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      caught = e;
      index++;
      throw e;
    }
    assert.fail(path+" rounded without a required reference date");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],R,path);
    assert.ok(!inside && typeof args[1] === "function",path);
    inside = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    inside = false;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,attempts,path);
  assert.equal(errors.size,index,path);
  assert.equal(bags.size,high ? 10 : 3,path);
  assert.deepEqual(names.map(k=>receiver[k]),values,path);
}
