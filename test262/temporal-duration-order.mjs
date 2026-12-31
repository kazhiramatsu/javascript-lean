import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { relativeEnvironment } from "./temporal-relative-calendar.mjs";

const root = "test/built-ins/Temporal/Duration/compare/";
const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const zero = Array(10).fill(0);
const five = Array(10).fill(5);
const plans = new Map([
  ["compare-no-precision-loss",[
    [[0,0,0,200],[0,0,0,200,0,0,0,0,0,1]],
    [[0,1,-1,"notSameValue"]]
  ]],
  ["instances-identical",[
    [[0,0,0,...five.slice(3)],[0,0,0,...five.slice(3)],five,five,
      [5,5,5,5,4,65,5,5,5,5]],
    [[0,1,0],[2,3,0],[2,4,null]]
  ]],
  ["options-undefined",[
    [[1],[0,12]],
    [[0,1,null],[0,1,null,"throws",true]]
  ]],
  ["relativeto-undefined-throw-on-calendar-units",[
    [[0,0,0,1],[0,0,0,2],[0,0,1],[0,1],[1]],
    [[0,1,-1],[2,0,null],[0,2,null],[3,0,null],[0,3,null],[4,0,null],[0,4,null]]
  ]]
]);

export function durationOrderSite(path) {
  if (!path.startsWith(root) || !path.endsWith(".js")) return;
  const plan = plans.get(path.slice(root.length,-3));
  if (plan) return {profile:"temporalDurationOrder",features:["Temporal"],plan};
}

// Revisit the same values by identity. Rejected pairs must raise a distinct
// local RangeError on every call, including the explicit undefined case.
export function observeDurationOrder({path},script,ctx) {
  return observeOrder(path,script,ctx,durationOrderSite(path).plan);
}

export function observeOrder(path,script,ctx,[inputs,steps]) {
  const {D,H,R,P,O} = relativeEnvironment(ctx);
  const refs = new Map(), errors = new Set(), dates = new Map(), bags = new Set();
  let index = 0, enabled = false, observed = false;
  function inspect(id,obj) {
    assert.equal(Object.getPrototypeOf(obj),D.prototype,path);
    if (!refs.has(id)) {
      assert.ok(![...refs.values()].includes(obj),path);
      refs.set(id,obj);
    }
    assert.equal(refs.get(id),obj,path);
    const wanted = inputs[id];
    assert.deepEqual(fields.map(k=>obj[k]),[...wanted,...zero.slice(wanted.length)],path);
  }
  wrap(D,"compare",(fn,self,args)=>{
    assert.equal(self,D,path);
    assert.ok(!observed && index < steps.length,path);
    const [left,right,result,,explicit] = steps[index];
    assert.equal(enabled,result === null,path);
    assert.equal(args.length,explicit ? 3 : 2,path);
    const reads = [], passed = [...args];
    if (typeof explicit === "string") {
      const opts = args[2];
      assert.equal(Object.getPrototypeOf(opts),O,path);
      assert.ok(!bags.has(opts),path);
      bags.add(opts);
      assert.deepEqual(Reflect.ownKeys(opts),["relativeTo"],path);
      const date = opts.relativeTo;
      assert.equal(Object.getPrototypeOf(date),P.prototype,path);
      assert.equal(date.toString(),explicit,path);
      assert.equal(date.calendarId,"iso8601",path);
      if (dates.has(explicit)) assert.equal(dates.get(explicit),date,path);
      dates.set(explicit,date);
      passed[2] = new Proxy(opts,{get(obj,key,receiver) {
        reads.push(key);
        return Reflect.get(obj,key,receiver);
      }});
    } else {
      assert.equal(args[2],undefined,path);
    }
    inspect(left,args[0]);
    inspect(right,args[1]);
    if (enabled) {
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),R.prototype,path);
        assert.equal(e.constructor,R,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        observed = true;
        throw e;
      }
      assert.fail(path+" compared distinct calendar records without relativeTo");
    }
    const n = Reflect.apply(fn,self,passed);
    assert.deepEqual(reads,typeof explicit === "string" ? ["relativeTo"] : [],path);
    assert.equal(n,result,path);
    observed = true;
    return n;
  });
  for (const name of ["throws","sameValue","notSameValue"]) {
    wrap(H,name,(fn,self,args)=>{
      assert.equal(self,H,path);
      assert.ok(!enabled && index < steps.length,path);
      const [,,result,method] = steps[index];
      assert.equal(name,method ?? (result === null ? "throws" : "sameValue"),path);
      if (result === null) {
        assert.equal(observed,false,path);
        assert.equal(args[0],R,path);
        assert.equal(typeof args[1],"function",path);
        enabled = true;
      } else {
        assert.equal(args[0],result,path);
        assert.equal(args[1],method === "notSameValue" ? 0 : result,path);
      }
      const reply = Reflect.apply(fn,self,args);
      assert.ok(observed,path);
      enabled = observed = false;
      index++;
      return reply;
    });
  }
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,steps.length,path);
  assert.equal(refs.size,inputs.length,path);
  assert.equal(bags.size,steps.filter(step=>typeof step[4] === "string").length,path);
  assert.equal(errors.size,steps.filter(([,,v])=>v === null).length,path);
  for (const [id,value] of refs) inspect(id,value);
}
