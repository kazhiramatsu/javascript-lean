import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape=/^test\/built-ins\/Temporal\/(\w+)\/prototype\/(since|until)\/([\w-]+)\.js$/;
// [since, until] gives the number of complete helper comparisons in each script.
const cases={
  Instant:{
    "largest-unit-default":[2,0],
    "largestunit":[7,0],
    "minutes-and-hours":[2,2],
    "options-may-be-function":[1,1],
    "rounding-increments":[6,6],
    "largestunit-default":[0,2],
  },
  PlainDate:{
    "largestunit":[3,0],
    "weeks-months":[2,2],
    "no-options":[0,11],
  },
  PlainDateTime:{
    "balance-negative-duration":[2,2],
    "largestunit":[3,0],
    "no-unnecessary-units":[3,2],
    "returns-days":[5,4],
    "rounding-at-limits":[6,6],
    "roundingincrement-basic":[6,6],
    "subseconds":[3,3],
    "units-changed":[0,9],
  },
  PlainTime:{
    "largestunit":[5,5],
    "result-sub-second":[3,3],
  },
  PlainYearMonth:{
    "largestunit-auto":[2,2],
    "largestunit-months":[2,2],
    "largestunit-years":[2,2],
  },
  ZonedDateTime:{
    "can-return-lower-or-higher-units":[6,6],
    "defaults-to-returning-hours":[5,5],
    "does-not-include-higher-units-than-necessary":[3,3],
    "largestunit":[11,0],
    "negative-epochnanoseconds":[1,1],
    "rounding-increments":[6,6],
  },
};
const time=["hour","minute","second","millisecond","microsecond","nanosecond"];
const date=["year","month","monthCode","day"];
const fields={
  Instant:["epochNanoseconds"], ZonedDateTime:["epochNanoseconds","timeZoneId","calendarId"],
  Duration:["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"],
  PlainDate:date, PlainTime:time, PlainDateTime:[...date,...time], PlainYearMonth:date.slice(0,3),
};
const optionOrder=["largestUnit","roundingIncrement","roundingMode","smallestUnit"];
const snapshot=(x,f)=>fields[f].map(k=>x[k]);

export function spanSeriesSite(path) {
  const m=shape.exec(path);
  if (!m) return;
  const [,family,op,file]=m;
  if (!Object.hasOwn(cases,family) || !Object.hasOwn(cases[family],file)) return;
  const count=cases[family][file][Number(op==="until")];
  if (!count) return;
  const features=["Temporal"];
  if (["Instant","ZonedDateTime"].includes(family) && file==="largestunit") features.push("BigInt");
  if (file==="result-sub-second") features.push("arrow-function");
  return {profile:"temporalSpanSeries",features,family,count,op,file};
}

// The pristine Script runs first. Observe the second execution in a
// separate realm. The options proxy records the exact sequence of Gets.
export function observeSpanSeries({path},script,ctx) {
  const {family,op,count,file}=spanSeriesSite(path);
  const {Temporal:T,TemporalHelpers:H,Object:O,Function:F}=
    new Script("({Temporal,TemporalHelpers,Object,Function})").runInContext(ctx,{timeout:1000});
  const proto=T[family].prototype, outputs=new Set(), inputs=new Map(), bags=new Set();
  const remember=x=>{
    assert.equal(Object.getPrototypeOf(x),proto,path);
    const values=snapshot(x,family);
    if (inputs.has(x)) assert.deepEqual(inputs.get(x),values,path);
    else inputs.set(x,values);
  };
  let checked=0, pending;
  proto[op]=new Proxy(proto[op],{
    apply(fn,self,args) {
      assert.equal(pending,undefined,path);
      assert.ok(args.length===1 || args.length===2,path);
      remember(self);
      if (file==="no-options") {
        assert.equal(typeof args[0],"string",path);
        assert.equal(args.length,1,path);
      } else remember(args[0]);
      const options=args[1], reads=[];
      if (options!==undefined) {
        assert.ok(!bags.has(options),path);
        bags.add(options);
        assert.equal(Object.getPrototypeOf(options),
          file==="options-may-be-function"?F.prototype:O.prototype,path);
        args[1]=new Proxy(options,{
          get(target,key,receiver) { reads.push(key); return Reflect.get(target,key,receiver); },
        });
      }
      const result=Reflect.apply(fn,self,args);
      assert.deepEqual(reads,options===undefined?[]:optionOrder,path);
      assert.equal(Object.getPrototypeOf(result),T.Duration.prototype,path);
      assert.ok(!inputs.has(result) && !outputs.has(result),path);
      outputs.add(result);
      pending=result;
      return result;
    },
  });
  H.assertDuration=new Proxy(H.assertDuration,{
    apply(fn,self,args) {
      assert.equal(self,H,path);
      assert.ok(pending!==undefined && pending===args[0],path);
      assert.ok(args.length>=11 && args.length<=13,path);
      if (args.length===13) assert.equal(args[11],0,path);
      if (args.length>=12) assert.equal(typeof args.at(-1),"string",path);
      assert.deepEqual(snapshot(pending,"Duration"),[...args].slice(1,11),path);
      pending=undefined;
      ++checked;
      return Reflect.apply(fn,self,args);
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.equal(pending,undefined,path);
  assert.deepEqual([outputs.size,checked],[count,count],path);
  for (const [x,values] of inputs) assert.deepEqual(snapshot(x,family),values,path);
}
