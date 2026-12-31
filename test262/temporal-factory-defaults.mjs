import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(ZonedDateTime|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|PlainMonthDay)\/from\/overflow-undefined\.js$/;

export function factoryDefaultsSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const family = hit[1];
  const helper = family.startsWith("Plain");
  return {family,helper,profile:helper ? "temporalFactoryDefaultsHelper" : "temporalFactoryDefaults",features:["Temporal"]};
}

const era = ["calendarId","era","calendarId","eraYear"];
const date = [...era,"year","month","monthCode","day"];
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const outputs = {
  PlainDate:date,
  PlainDateTime:[...date,...time],
  PlainTime:time,
  PlainYearMonth:[...era,"year","month","monthCode","toString"],
  PlainMonthDay:["monthCode","day","toString"],
  ZonedDateTime:["epochNanoseconds"],
};
const times = time.toSorted();
const dates = ["day","month","monthCode","year"];
const bags = {
  PlainDate:["calendar",...dates],
  PlainTime:times,
  PlainMonthDay:["calendar",...dates],
  PlainYearMonth:["calendar","month","monthCode","year"],
  PlainDateTime:["calendar",...[...times,...dates].sort()],
  ZonedDateTime:["calendar",...[...times,...dates,"offset","timeZone"].sort()],
};
export function calendarFields(family) {
  return [...bags[family]];
}

const globals = new Script("({T:Temporal,H:assert,A:Array.prototype,O:Object.prototype,F:Function.prototype})");
const getHelpers = new Script("TemporalHelpers");

function watchReads(obj,log) {
  return new Proxy(obj,{get(target,k,receiver) {
    log.push(k);
    return Reflect.get(target,k,receiver);
  }});
}

// A second realm follows the loop argument, records, options and result
// reads. The first run has no wrappers. Never proxy a branded receiver.
export function observeFactoryDefaults({path},script,ctx) {
  const {family,helper} = factoryDefaultsSite(path);
  const {T,H,A,O,F} = globals.runInContext(ctx,{timeout:1000});
  const C = T[family], proto = C.prototype;
  const seen = new Set(), settings = new Set(), reads = [];
  const expectedKeys = helper ? ["overflow"] : ["disambiguation","offset","overflow"];
  let initial, records, current, argument, inLoop = false, returned = false;
  let count = 0, verified = 0, index = 0;
  T[family] = new Proxy(C,{construct(fn,args,target) {
    assert.equal(target,T[family],path);
    assert.equal(initial,undefined,path);
    initial = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(initial),proto,path);
    seen.add(initial);
    return initial;
  }});
  wrap(A,"forEach",(fn,self,args)=>{
    if (!initial || self[0] !== initial) return Reflect.apply(fn,self,args);
    assert.ok(!inLoop && !returned,path);
    assert.equal(self.length,2,path);
    assert.equal(typeof self[1],"string",path);
    assert.equal(args.length,1,path);
    inLoop = true;
    const body = new Proxy(args[0],{apply(cb,receiver,actual) {
      assert.equal(actual.length,3,path);
      assert.equal(actual[2],self,path);
      assert.equal(actual[1],index,path);
      argument = actual[0];
      assert.equal(argument,self[index],path);
      assert.equal(count,index * 3,path);
      const end = Reflect.apply(cb,receiver,actual);
      index++;
      assert.equal(count,index * 3,path);
      assert.equal(verified,count,path);
      return end;
    }});
    const out = Reflect.apply(fn,self,[body]);
    assert.equal(index,2,path);
    inLoop = false;
    returned = true;
    return out;
  });
  wrap(C,"from",(fn,self,args)=>{
    assert.equal(self,T[family],path);
    assert.equal(args.length,2,path);
    assert.equal(count,verified,path);
    assert.ok(initial && !current,path);
    const [input,option] = args;
    assert.equal(inLoop,count < 6,path);
    if (inLoop) assert.equal(input,argument,path);
    else {
      assert.ok(returned,path);
      records ??= input;
      assert.equal(input,records,path);
      assert.equal(Object.getPrototypeOf(input),O,path);
    }
    const slot = count % 3;
    assert.ok(!settings.has(option),path);
    settings.add(option);
    assert.equal(Object.getPrototypeOf(option),slot === 2 ? F : O,path);
    if (slot === 2) {
      assert.equal(typeof option,"function",path);
      assert.equal(option.length,0,path);
    } else {
      assert.deepEqual(Reflect.ownKeys(option),slot === 0 ? ["overflow"] : [],path);
      if (slot === 0) assert.deepEqual(Object.getOwnPropertyDescriptor(option,"overflow"),
        {value:undefined,enumerable:true,writable:true,configurable:true},path);
    }
    const events = [];
    const param = inLoop ? input : watchReads(input,events);
    current = Reflect.apply(fn,self,[param,watchReads(option,events)]);
    assert.deepEqual(events,inLoop ? expectedKeys : [...bags[family],...expectedKeys],path);
    assert.ok(!seen.has(current),path);
    assert.equal(Object.getPrototypeOf(current),proto,path);
    assert.deepEqual(Reflect.ownKeys(current),[],path);
    seen.add(current);
    count++;
    return current;
  });
  function read(self,k) {
    assert.ok(current && current === self,path);
    assert.equal(k,outputs[family][reads.length],path);
    reads.push(k);
  }
  for (const [k,d] of Object.entries(Object.getOwnPropertyDescriptors(proto))) {
    if (typeof d.get !== "function") continue;
    const get = new Proxy(d.get,{apply(fn,self,args) {
      read(self,k);
      const value = Reflect.apply(fn,self,args);
      if (inLoop) assert.equal(value,Reflect.apply(fn,initial,[]),path);
      return value;
    }});
    Object.defineProperty(proto,k,{...d,get});
  }
  if (family === "PlainMonthDay" || family === "PlainYearMonth") {
    wrap(proto,"toString",(fn,self,args)=>{
      read(self,"toString");
      assert.equal(args.length,1,path);
      assert.equal(args[0].calendarName,"always",path);
      const s = Reflect.apply(fn,self,args);
      if (family === "PlainMonthDay") assert.equal(Number(s.split("-")[0]),1972,path);
      else assert.equal(Number(s.slice(1).split("-")[2].slice(0,2)),1,path);
      return s;
    });
  }
  const owner = helper ? getHelpers.runInContext(ctx,{timeout:1000}) : H;
  wrap(owner,helper ? "assert"+family : "sameValue",(fn,self,args)=>{
    assert.equal(self,owner,path);
    assert.ok(current && count === verified+1,path);
    if (helper) assert.equal(args[0],current,path);
    const result = Reflect.apply(fn,self,args);
    assert.deepEqual(reads,outputs[family],path);
    current = undefined;
    reads.length = 0;
    verified++;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(count,helper ? 9 : 7,path);
  assert.equal(verified,count,path);
  assert.equal(seen.size,count+1,path);
  assert.equal(settings.size,count,path);
}
