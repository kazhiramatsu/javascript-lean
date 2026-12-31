import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/prototype\/(add|subtract)\/result-out-of-range-([123])\.js$/;
const slots = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const names = [...slots].sort();
const width = {days:86400000000000n,seconds:1000000000n,milliseconds:1000000n,
  microseconds:1000n,nanoseconds:1n};
const limit = 2n**53n * width.seconds;
const bounds = [limit-width.seconds,limit-1024000000n,limit-1048576000n,limit-1073741824n];
const intrinsics = new Script("({D:Temporal.Duration,A:assert,R:RangeError,O:Object.prototype})");
const table = new Script("[durations,maxSec,maxMs,maxUs,maxNs]");
const pair = new Script("[one,two]");
const days = new Script("[duration1,duration2]");
const single = new Script("[duration]");
const message = "subtracting the negation of a large duration from the duration is out of bounds: ";

export function durationExcessSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1],group:Number(hit[2]),profile:"temporalDurationExcess",features:["Temporal"]};
}

function seconds(ns) {
  const digits = (ns<0n?-ns:ns).toString().padStart(10,"0");
  const rest = digits.slice(-9).replace(/0+$/,"");
  return (ns<0n?"-":"")+"PT"+digits.slice(0,-9)+(rest?"."+rest:"")+"S";
}

function input(group,sub,index) {
  if (group===1) {
    const k = index%4;
    return [slots[k+6],bounds[k]*(index<4?1n:-1n)];
  }
  if (group===2) return ["days",(index===0?1n:-1n)*104249991374n*width.days];
  return index===0 ? ["nanoseconds",bounds[3]*(sub?-1n:1n)] : ["microseconds",width.seconds];
}

// On a second run, distinguish the time-addition bound from a failure at
// the binary64 conversion of the largest balanced result field.
export function observeDurationExcess({path},script,ctx) {
  const {op,group} = durationExcessSite(path);
  const {D,A,R,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const sub = op==="subtract", loop = group===1, extra = loop && sub;
  const length = loop?8:group===2&&!sub?1:2;
  const seen = new Set(), inputs = [], values = new Map();
  let index = 0, state = "init", negated, printed, caught;
  function fresh(obj,proto) {
    assert.ok(!seen.has(obj),path);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    seen.add(obj);
  }
  function unchanged() {
    for (const [obj,{fields}] of values) assert.deepEqual(slots.map(k=>obj[k]),fields,path);
  }
  function record(obj,key,ns) {
    fresh(obj,D.prototype);
    const n = Number(ns/width[key]);
    assert.equal(BigInt(n)*width[key],ns,path);
    const fields = slots.map(k=>k===key?n:0);
    assert.deepEqual(slots.map(k=>obj[k]),fields,path);
    values.set(obj,{fields,ns,key});
  }
  wrap(D,"from",(fn,self,args)=>{
    assert.equal(state,"init",path);
    assert.equal(self,D,path);
    assert.equal(args.length,1,path);
    const [key,ns] = input(group,sub,inputs.length);
    const bag = args[0], order = [];
    fresh(bag,O);
    assert.deepEqual(Reflect.ownKeys(bag),[key],path);
    assert.equal(BigInt(bag[key])*width[key],ns,path);
    assert.ok(ns>-limit && ns<limit,path);
    const observed = new Proxy(bag,{get(obj,name,receiver) {
      order.push(name);
      return Reflect.get(obj,name,receiver);
    }});
    const obj = Reflect.apply(fn,self,[observed]);
    assert.deepEqual(order,names,path);
    record(obj,key,ns);
    inputs.push(obj);
    if (inputs.length===length) state = extra?"format":"assert";
    return obj;
  });
  wrap(D.prototype,"toString",(fn,self,args)=>{
    assert.equal(state,"format",path);
    assert.equal(self,inputs[index],path);
    assert.equal(args.length,0,path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(value,seconds(values.get(self).ns),path);
    printed = message+value;
    state = "assert";
    return value;
  });
  wrap(D.prototype,"negated",(fn,self,args)=>{
    assert.equal(state,"negate",path);
    assert.equal(self,inputs[index],path);
    assert.equal(args.length,0,path);
    const result = Reflect.apply(fn,self,args);
    const {ns,key} = values.get(self);
    record(result,key,-ns);
    negated = result;
    state = "invoke";
    return result;
  });
  wrap(D.prototype,op,(fn,self,args)=>{
    assert.equal(state,"invoke",path);
    assert.equal(self,inputs[index],path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],extra ? negated : loop||length===1 ? self : inputs[1],path);
    const left = values.get(self).ns, right = values.get(args[0]).ns;
    const total = left+(sub?-right:right);
    const abs = total<0n ? -total : total;
    if (group===3) {
      assert.equal(abs,limit-73741824n,path);
      const stored = BigInt(Number(total/1000n))*1000n+total%1000n;
      assert.ok(stored>=limit || stored<=-limit,path);
    } else {
      assert.equal(total,left*2n,path);
      assert.ok(abs>=limit,path);
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      fresh(error,R.prototype);
      assert.equal(error.constructor,R,path);
      unchanged();
      caught = error;
      state = "thrown";
      throw error;
    }
    assert.fail(path);
  });
  wrap(A,"throws",(fn,self,args)=>{
    assert.equal(state,"assert",path);
    assert.equal(self,A,path);
    assert.equal(args.length,extra?3:2,path);
    assert.equal(args[0],R,path);
    assert.equal(typeof args[1],"function",path);
    if (extra) assert.equal(args[2],printed,path);
    const body = args[1];
    const bodyProxy = new Proxy(body,{apply(target,receiver,xs) {
      try { Reflect.apply(target,receiver,xs); }
      catch (error) {
        assert.equal(error,caught,path);
        assert.equal(state,"thrown",path);
        state = "caught";
        throw error;
      }
      assert.fail(path);
    }});
    state = extra?"negate":"invoke";
    const result = Reflect.apply(fn,self,[R,bodyProxy,...Array.from(args).slice(2)]);
    assert.equal(state,"caught",path);
    index++;
    state = index===(loop?8:1)?"done":extra?"format":"assert";
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(state,"done",path);
  assert.equal(inputs.length,length,path);
  assert.equal(values.size,length+(extra?8:0),path);
  if (loop) {
    const [array,...locals] = table.runInContext(ctx,{timeout:1000});
    assert.equal(array.length,length,path);
    inputs.forEach((x,i)=>assert.equal(array[i],x,path));
    locals.forEach((x,i)=>assert.equal(BigInt(x)*width[slots[i+6]],bounds[i],path));
  } else {
    const vars = (group===3?pair:sub?days:single).runInContext(ctx,{timeout:1000});
    inputs.forEach((x,i)=>assert.equal(vars[i],x,path));
  }
  unchanged();
}
