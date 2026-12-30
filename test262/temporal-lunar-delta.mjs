import assert from "node:assert/strict";
import { Script } from "node:vm";
import { destination } from "./temporal-move.mjs";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/(chinese|dangi)-calendar-dates\.js$/;

export function lunarDeltaSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,family,method,calendar] = hit;
  return {family,method,calendar,features:["Temporal"],profile:"temporalLunarDelta"};
}

const units = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const stamp = v => units.map(k=>v[k]);
const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});

// The first realm ran the unmodified script. Follow the actual data
// dependencies in this second realm, including duration.negated() and
// the two distinct Duration objects supplied to the helper.
export function observeLunarDelta(row,script,ctx) {
  const {path} = row;
  const {family,method,calendar} = lunarDeltaSite(path);
  const C = ctx.Temporal[family], D = ctx.Temporal.Duration;
  const helper = lexical(ctx,"TemporalHelpers");
  const since = method === "since";
  const keys = family === "PlainYearMonth" ? ["months","years"] : ["days","weeks","months","years"];
  const seen = new Set();
  let trace, count = 0;
  function wrap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  function fresh(o,prototype) {
    assert.equal(Object.getPrototypeOf(o),prototype,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
    return o;
  }
  function day(date) {
    const plan = validateYear(calendar,date.year);
    return plan.start+plan.widths.slice(0,date.month-1).reduce((a,b)=>a+b,0)+(date.day??1)-1;
  }
  wrap(D,"from",(fn,self,args)=>{
    assert.ok(!trace && count < keys.length,path);
    assert.equal(self,D,path);
    assert.equal(args.length,1,path);
    const [input] = args;
    const expected = fresh(Reflect.apply(fn,self,args),D.prototype);
    const fields = units.map(k=>input[k]??0);
    assert.deepEqual(stamp(expected),fields,path);
    trace = {input,expected,fields};
    return expected;
  });
  wrap(C,"from",(fn,self,args)=>{
    assert.equal(self,C,path);
    assert.ok(trace && !trace.start,path);
    assert.equal(args.length,1,path);
    trace.bag = fresh(args[0],ctx.Object.prototype);
    const date = fresh(Reflect.apply(fn,self,args),C.prototype);
    verifyDate(date,family,calendar,path,true);
    trace.start = date;
    return date;
  });
  wrap(D.prototype,"negated",(fn,self,args)=>{
    assert.ok(since && trace?.start && !trace.reverse,path);
    assert.equal(self,trace.expected,path);
    assert.equal(args.length,0,path);
    const reversed = fresh(Reflect.apply(fn,self,args),D.prototype);
    assert.deepEqual(stamp(reversed),trace.fields.map(v=>v===0?0:-v),path);
    trace.reverse = reversed;
    return reversed;
  });
  wrap(C.prototype,"add",(fn,self,args)=>{
    assert.ok(trace?.start && !trace.end,path);
    assert.equal(self,trace.start,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],since?trace.reverse:trace.expected,path);
    const date = fresh(Reflect.apply(fn,self,args),C.prototype);
    verifyDate(date,family,calendar,path,true);
    assert.equal(day(date),destination(calendar,self,stamp(args[0]),false),path);
    trace.end = date;
    return date;
  });
  wrap(C.prototype,method,(fn,self,args)=>{
    assert.ok(trace?.end && !trace.actual,path);
    assert.equal(self,trace.start,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],trace.end,path);
    fresh(args[1],ctx.Object.prototype);
    assert.deepEqual(Reflect.ownKeys(args[1]),["largestUnit"],path);
    assert.equal(args[1].largestUnit,keys[count],path);
    trace.actual = fresh(Reflect.apply(fn,self,args),D.prototype);
    return trace.actual;
  });
  const visits = [];
  wrap(helper,"assertDurationsEqual",(fn,self,args)=>{
    assert.ok(trace?.actual,path);
    assert.equal(self,helper,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],trace.actual,path);
    assert.equal(args[1],trace.expected,path);
    assert.equal(args[2],keys[count],path);
    for (const value of [trace.expected,trace.actual]) assert.deepEqual(stamp(value),trace.fields,path);
    const result = Reflect.apply(fn,self,args);
    visits.push(trace);
    trace = undefined;
    count++;
    return result;
  });
  script.runInContext(ctx,{timeout:3000});
  assert.equal(trace,undefined,path);
  assert.equal(count,keys.length,path);
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  const table = lexical(ctx,"durationCases");
  assert.deepEqual(Reflect.ownKeys(table),keys,path);
  for (const [index,{input,bag}] of visits.entries()) {
    const item = table[keys[index]];
    assert.equal(item.duration,input,path);
    assert.notEqual(item.startDate,bag,path);
    assert.deepEqual({...bag},{...item.startDate,...(family==="ZonedDateTime"?{timeZone:"UTC"}:{}),calendar},path);
  }
}
