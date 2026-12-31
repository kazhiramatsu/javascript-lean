import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/prototype\/(add|subtract)\/(nanoseconds-is-number-max-safe-integer|precision-exact-mathematical-values|precision-no-floating-point-loss)\.js$/;
const intrinsics = new Script("({D:Temporal.Duration,H:TemporalHelpers,O:Object.prototype})");
const pair = new Script("[duration1,duration2]");
const triple = new Script("[duration1,duration2,nanos]");
const slots = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = [...slots].sort();
const widths = [86400000000000n,3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n];

export function durationExactSumSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1],kind:hit[2],profile:"temporalDurationExactSum",features:["Temporal"]};
}

function argumentsFor(kind,s) {
  switch (kind) {
    case "nanoseconds-is-number-max-safe-integer":
      return [{nanoseconds:Number.MAX_SAFE_INTEGER},{nanoseconds:s*2,days:s}];
    case "precision-exact-mathematical-values":
      return [{microseconds:2**53,nanoseconds:0},{microseconds:s,nanoseconds:s*1000}];
    case "precision-no-floating-point-loss":
      return [{seconds:4503599627370495,nanoseconds:499999999},
        {seconds:s*(4503599627370495-86400),nanoseconds:s*499999999,days:s}];
  }
}

function total(fields) {
  return widths.reduce((acc,width,i)=>acc+BigInt(fields[3+i])*width,0n);
}

// Reconstruct from the observed input slots. Keep the operation in exact
// nanoseconds until each balanced field has been separated.
function balance(ns,start,path) {
  const result = slots.map(()=>0);
  for (let i=start-3; i<widths.length; i++) {
    const value = ns/widths[i];
    ns %= widths[i];
    result[i+3] = Number(value);
    assert.equal(BigInt(result[i+3]),value,path);
  }
  assert.equal(ns,0n,path);
  return result;
}

export function observeDurationExactSum({path},script,ctx) {
  const {op,kind} = durationExactSumSite(path);
  const {D,H,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const direct = kind==="precision-exact-mathematical-values";
  const s = op==="add"?1:-1;
  const records = argumentsFor(kind,s);
  const seen = new Set(), inputs = [], reads = obj=>slots.map(key=>obj[key]);
  let result, expected, reference, done = false;
  function fresh(obj,proto) {
    assert.ok(!seen.has(obj),path);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    seen.add(obj);
  }
  wrap(D,"from",(fn,self,args)=>{
    assert.equal(self,D,path);
    assert.equal(args.length,1,path);
    assert.ok(inputs.length<2,path);
    const bag = args[0], record = records[inputs.length], order = [];
    fresh(bag,O);
    assert.deepEqual(Reflect.ownKeys(bag),Object.keys(record),path);
    for (const [k,v] of Object.entries(record)) assert.equal(bag[k],v,path);
    const object = Reflect.apply(fn,self,[new Proxy(bag,{get(target,name,receiver) {
      order.push(name);
      return Reflect.get(target,name,receiver);
    }})]);
    assert.deepEqual(order,keys,path);
    fresh(object,D.prototype);
    const fields = reads(object);
    assert.deepEqual(fields,slots.map(k=>record[k]??0),path);
    inputs.push({object,fields});
    return object;
  });
  wrap(D.prototype,op,(fn,self,args)=>{
    assert.equal(inputs.length,2,path);
    assert.equal(result,undefined,path);
    assert.equal(self,inputs[0].object,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],inputs[1].object,path);
    const ns = total(inputs[0].fields)+BigInt(s)*total(inputs[1].fields);
    expected = balance(ns,direct?8:3,path);
    reference = kind==="nanoseconds-is-number-max-safe-integer"?ns-widths[0]:ns;
    result = Reflect.apply(fn,self,args);
    fresh(result,D.prototype);
    assert.deepEqual(reads(result),expected,path);
    assert.equal(total(reads(result)),ns,path);
    return result;
  });
  wrap(H,"assertDuration",(fn,self,args)=>{
    assert.ok(result && !done,path);
    assert.equal(self,H,path);
    assert.equal(args[0],result,path);
    assert.deepEqual(Array.from(args).slice(1),[...expected,"duration1."+op+"(duration2)"],path);
    const value = Reflect.apply(fn,self,args);
    done = true;
    return value;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.ok(done,path);
  const vars = (direct?pair:triple).runInContext(ctx,{timeout:1000});
  if (!direct) assert.equal(vars[2],reference,path);
  inputs.forEach(({object,fields},i)=>{
    assert.equal(vars[i],object,path);
    assert.deepEqual(reads(object),fields,path);
  });
  assert.deepEqual(reads(result),expected,path);
}
