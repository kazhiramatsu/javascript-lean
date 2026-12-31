import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|PlainTime)\/(compare|from|prototype\/(?:add|subtract))\/argument-duration-precision-exact-numerical-values\.js$/;
const duration = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = [...duration].sort();
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const original = new Script("({D:Temporal.Duration,T:Temporal.PlainTime,H:assert,R:RangeError,O:Object.prototype})");
const bound = new Script("instance");
const ordinary = new Script("cases");
const combined = new Script("[...balanceFailCases,...balanceSuccessCases]");
const limit = 2n**53n * 1000000000n;
const zero = Array(10).fill(0);

export function binaryDurationSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  const member = method.includes("/");
  if (!member && family !== "Duration") return;
  return {family,op:method.split("/").at(-1),member,
    profile:"temporalBinaryDuration",features:["Temporal"]};
}

function clock(ns) {
  const day = 86400000000000n;
  ns = (ns%day+day)%day;
  return [3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n].map(width=>{
    const value = ns/width;
    ns %= width;
    return Number(value);
  });
}

function seconds(ns) {
  const decimal = ns.toString().padStart(10,"0");
  return "PT"+decimal.slice(0,-9)+"."+decimal.slice(-9).replace(/0+$/,"")+"S";
}

// Observe the actual binary64 coefficients. Reconstruct totals with BigInt,
// including the *second* conversion of a balanced millisecond component.
export function observeBinaryDuration({path},script,ctx) {
  const {op,member,family} = binaryDurationSite(path);
  const {D,T,H,R,O} = original.runInContext(ctx,{timeout:1000});
  const isTime = family === "PlainTime";
  const two = member && !isTime;
  const owner = member ? (isTime ? T : D).prototype : D;
  const results = new Set(), errors = new Set(), bags = [];
  let receiver, pending, checking = false, marks = 0, printed = 0, lastTime;
  const read = (obj,names) => names.map(k=>obj[k]);
  wrap(owner,op,(fn,self,args)=>{
    const index = bags.length;
    const fail = two && index<2;
    assert.equal(checking,fail,path);
    assert.equal(pending,undefined,path);
    if (member) {
      receiver ??= self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(self),owner,path);
      assert.deepEqual(read(self,isTime?time:duration),zero.slice(0,isTime?6:10),path);
    } else assert.equal(self,D,path);
    assert.equal(args.length,op==="compare"?2:1,path);
    const obj = args[0];
    assert.ok(args.every(arg=>arg===obj) && !bags.includes(obj),path);
    assert.equal(Object.getPrototypeOf(obj),O,path);
    bags.push(obj);
    const k = index%2===0 ? 1n : -1n;
    const sign = op==="subtract"?-k:k;
    const large = two && index>=2;
    const ms = large ? 4503599627370496500n : 4503599627370497000n;
    const us = large ? 4503599627370493500000n : 4503599627370495000000n;
    const sec = large ? 2n : 0n;
    assert.deepEqual(Reflect.ownKeys(obj),duration.slice(large?6:7,9),path);
    if (large) assert.equal(obj.seconds,Number(k*sec),path);
    assert.equal(obj.milliseconds,Number(k*ms),path);
    assert.equal(obj.microseconds,Number(k*us),path);
    assert.equal(sec*1000000000n+ms*1000000n+us*1000n,limit,path);
    const ns = sec*1000000000n+k*(BigInt(obj.milliseconds)*1000000n+BigInt(obj.microseconds)*1000n);
    assert.ok(ns<limit,path);
    const order = [];
    const traced = new Proxy(obj,{get(o,key,recv) {
      order.push(key);
      return Reflect.get(o,key,recv);
    }});
    let output;
    try { output = Reflect.apply(fn,self,args.map(()=>traced)); }
    catch (error) {
      assert.ok(fail,path);
      assert.equal(Object.getPrototypeOf(error),R.prototype,path);
      assert.equal(error.constructor,R,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      const stored = BigInt(Number(ns/1000000n))*1000000n+ns%1000000n;
      assert.ok(stored>=limit,path);
      throw error;
    } finally {
      assert.deepEqual(order,Array.from(args).flatMap(()=>keys),path);
    }
    assert.ok(!fail,path);
    if (op==="compare") {
      assert.equal(output,0,path);
      pending = {value:output};
    } else {
      assert.equal(Object.getPrototypeOf(output),isTime?T.prototype:D.prototype,path);
      assert.ok(output!==receiver && !results.has(output),path);
      results.add(output);
      if (isTime) {
        assert.deepEqual(read(output,time),clock(ns*sign),path);
        lastTime = output;
      } else {
        const fields = large ? [
          ns/1000000000n,ns/1000000n%1000n,ns/1000n%1000n,ns%1000n
        ] : [0n,BigInt(obj.milliseconds)*k,BigInt(obj.microseconds)*k,0n];
        assert.deepEqual(read(output,duration),
          [...zero.slice(0,6),...fields.map(n=>Number(sign*n))],path);
        pending = {object:output,value:(sign<0?"-":"")+seconds(ns)};
      }
    }
    return output;
  });
  wrap(D.prototype,"toString",(fn,self,args)=>{
    assert.equal(self,pending?.object,path);
    assert.equal(args.length,0,path);
    const output = Reflect.apply(fn,self,args);
    assert.equal(output,pending.value,path);
    delete pending.object;
    printed++;
    return output;
  });
  wrap(H,"sameValue",(fn,self,args)=>{
    assert.ok(pending && !pending.object && !checking,path);
    assert.equal(self,H,path);
    assert.equal(args.length,3,path);
    assert.deepEqual(Array.from(args).slice(0,2),[pending.value,pending.value],path);
    assert.equal(typeof args[2],"string",path);
    pending = undefined;
    marks++;
    return Reflect.apply(fn,self,args);
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.ok(two && !checking && errors.size<2,path);
    assert.equal(self,H,path);
    assert.equal(args[0],R,path);
    const before = errors.size;
    checking = true;
    const output = Reflect.apply(fn,self,args);
    checking = false;
    assert.equal(errors.size,before+1,path);
    return output;
  });
  const out = script.runInContext(ctx,{timeout:3000});
  assert.equal(out,isTime?lastTime:undefined,path);
  const rows = (two?combined:ordinary).runInContext(ctx,{timeout:1000});
  assert.equal(rows.length,two?4:2,path);
  assert.equal(bags.length,rows.length,path);
  rows.forEach(([arg],i)=>assert.equal(arg,bags[i],path));
  if (member) assert.equal(receiver,bound.runInContext(ctx,{timeout:1000}),path);
  assert.equal(pending,undefined,path);
  assert.deepEqual([errors.size,marks,printed,results.size],
    [two?2:0,isTime?0:2,two||op==="from"?2:0,op==="compare"?0:2],path);
}
