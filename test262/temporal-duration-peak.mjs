import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/Duration\/(compare|from|prototype\/(?:add|subtract))\/argument-duration-max\.js$/;
const realm = new Script("({T:Temporal,A:assert,O:Object.prototype})");
const tables = new Script("[maxCases,minCases]");
const instance = new Script("instance");
const slots = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const keys = slots.slice().sort();
const scale = [86400000000000n,3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n];
const peak = 1000000000n*(2n**53n)-1n;
const blank = slots.map(()=>0);
const read = d=>slots.map(k=>d[k]);

export function durationPeakSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  return {op:hit[1].split("/").at(-1),profile:"temporalDurationPeak",features:["Temporal"]};
}

function amount(values) {
  return scale.reduce((a,unit,i)=>a+unit*BigInt(values[i+3]),0n);
}

function parts(sign,start) {
  let ns = BigInt(sign)*peak;
  const values = blank.slice();
  for (let i=start; i<slots.length; ++i) {
    values[i] = Number(ns/scale[i-3]);
    ns %= scale[i-3];
  }
  return values;
}

// Generate each spelling from the exact time limit. The date fields in
// from() are independent of that limit and disappear only at with().
function rows(op) {
  const out = [];
  for (const sign of [1,-1]) {
    for (let i=op==="from"?0:3; i<=6; ++i) {
      const start = Math.max(3,i);
      const values = parts(1,start);
      const calendar = i<3?4294967295:0;
      const date = (i<3?calendar+"YMW"[i]:"")+(start===3?values[3]+"D":"");
      const clock = (start<=4?values[4]+"H":"")+(start<=5?values[5]+"M":"")+
        values[6]+".999999999S";
      const text = (sign<0?"-":"")+"P"+date+"T"+clock;
      const bag = {};
      if (i<3) bag[slots[i]] = sign*calendar;
      bag[slots[start]] = sign*values[start];
      bag.nanoseconds = sign*Number(peak % scale[start-3]);
      const suffix = (sign<0?"min ":"max ")+slots[i];
      const parsed = parts(sign,start);
      if (i<3) parsed[i] = sign*calendar;
      out.push({sign,start,arg:text,parsed,descr:"string with "+suffix});
      out.push({sign,start,arg:bag,parsed:slots.map(k=>bag[k]??0),descr:"property bag with "+suffix});
    }
  }
  return out;
}

export function observeDurationPeak({path},script,ctx) {
  const {T,A,O} = realm.runInContext(ctx,{timeout:1000});
  const {op} = durationPeakSite(path);
  const D = T.Duration, compare = op==="compare", arithmetic = op==="add" || op==="subtract";
  const edit = op==="from" || op==="subtract";
  const plan = rows(op);
  const seen = new Set(), inputs = [];
  let state = arithmetic?"initial":compare?"zero":"call", index = 0, second = false;
  let zero, result, expected, previous;
  function check(d,values) {
    assert.equal(Object.getPrototypeOf(d),D.prototype,path);
    assert.deepEqual(read(d),values,path);
  }
  function fresh(d,values) {
    assert.ok(!seen.has(d),path);
    seen.add(d);
    check(d,values);
    return d;
  }
  function convert(fn,self,args,pos,want) {
    const arg = args[pos];
    if (typeof want==="string") {
      assert.equal(arg,want,path);
      return Reflect.apply(fn,self,args);
    }
    assert.equal(Object.getPrototypeOf(arg),O,path);
    assert.deepEqual(Reflect.ownKeys(arg),Object.keys(want),path);
    assert.deepEqual({...arg},want,path);
    const order = [];
    const observed = Array.from(args);
    observed[pos] = new Proxy(arg,{get(obj,k,r) {
      order.push(k);
      return Reflect.get(obj,k,r);
    }});
    const value = Reflect.apply(fn,self,observed);
    assert.deepEqual(order,keys,path);
    assert.deepEqual({...arg},want,path);
    return value;
  }
  const descriptor = Object.getOwnPropertyDescriptor(T,"Duration");
  Object.defineProperty(T,"Duration",{...descriptor,value:new Proxy(D,{
    construct(fn,args,target) {
      assert.equal(state,compare?"zero":"initial",path);
      assert.equal(target,T.Duration,path);
      assert.equal(args.length,0,path);
      zero = fresh(Reflect.construct(fn,args,target),blank);
      state = "call";
      return zero;
    }
  })});
  wrap(arithmetic?D.prototype:D,op,(fn,self,args)=>{
    assert.equal(state,"call",path);
    assert.equal(self,arithmetic?zero:T.Duration,path);
    assert.equal(args.length,compare?2:1,path);
    const row = plan[index];
    if (compare) assert.equal(args[second?0:1],zero,path);
    if (compare || arithmetic) check(zero,blank);
    const pos = second?1:0;
    if (second) assert.equal(inputs[index],args[pos],path);
    else inputs.push(args[pos]);
    assert.equal(amount(row.parsed),BigInt(row.sign)*peak,path);
    const value = convert(fn,self,args,pos,row.arg);
    if (compare || arithmetic) check(zero,blank);
    if (compare) {
      expected = second?-row.sign:row.sign;
      assert.equal(value,expected,path);
      state = "assert";
      return value;
    }
    const sign = op==="subtract"?-row.sign:row.sign;
    previous = arithmetic?parts(sign,row.start):row.parsed;
    result = fresh(value,previous);
    assert.equal(amount(previous),BigInt(sign)*peak,path);
    state = edit?"with":"total";
    return value;
  });
  wrap(D.prototype,"with",(fn,self,args)=>{
    assert.equal(state,"with",path);
    assert.equal(self,result,path);
    assert.equal(args.length,1,path);
    const value = convert(fn,self,args,0,{years:0,months:0,weeks:0});
    check(self,previous);
    previous = [0,0,0,...previous.slice(3)];
    result = fresh(value,previous);
    state = "total";
    return value;
  });
  wrap(D.prototype,"total",(fn,self,args)=>{
    assert.equal(state,"total",path);
    assert.equal(self,result,path);
    assert.deepEqual(Array.from(args),["seconds"],path);
    const value = Reflect.apply(fn,self,args);
    check(self,previous);
    expected = (amount(previous)<0n?-1:1)*2**53;
    assert.equal(value,expected,path);
    state = "assert";
    return value;
  });
  wrap(A,"sameValue",(fn,self,args)=>{
    assert.equal(state,"assert",path);
    assert.equal(self,A,path);
    const suffix = compare?(second?" (second argument)":" (first argument)"):"";
    assert.deepEqual(Array.from(args),[expected,expected,"operation succeeds with "+plan[index].descr+suffix],path);
    const value = Reflect.apply(fn,self,args);
    second = compare && !second;
    if (!second) index++;
    state = compare?"zero":"call";
    return value;
  });
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(state,compare?"zero":"call",path);
  assert.equal(second,false,path);
  assert.equal(index,plan.length,path);
  const lists = tables.runInContext(ctx,{timeout:1000});
  for (const list of lists) assert.equal(list.length,plan.length/2,path);
  lists.flat().forEach(([arg,descr],i)=>{
    assert.equal(arg,inputs[i],path);
    assert.equal(descr,plan[i].descr,path);
  });
  if (arithmetic) {
    assert.equal(instance.runInContext(ctx,{timeout:1000}),zero,path);
    check(zero,blank);
  }
}
