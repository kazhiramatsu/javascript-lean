import assert from "node:assert/strict";
import { Script } from "node:vm";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const pattern=/^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(inLeapYear|monthsInYear|daysInYear)\/(?:basic-(chinese|dangi|hebrew|islamic-umalqura)|(chinese|dangi)-calendar-(dates|leap-days))\.js$/;

export function cycleInfo(path) {
  const m=pattern.exec(path);
  if (!m) return;
  const [,family,property,modern,legacy,topic]=m;
  if (property==="daysInYear" && modern!=="islamic-umalqura") return;
  if (legacy && (property==="inLeapYear")!==(topic==="dates")) return;
  return {family,property,calendar:modern??legacy,compact:!!legacy};
}
export const cycleProfile=path=>cycleInfo(path)?"temporalCycle":undefined;

const read=(ctx,id)=>new Script(id).runInContext(ctx,{timeout:1000});
function measure(plan,property,calendar) {
  const days=plan.widths.reduce((a,b)=>a+b,0);
  if (property==="monthsInYear") return plan.widths.length;
  if (property==="daysInYear") return days;
  return calendar==="islamic-umalqura"?days>354:!!plan.after;
}

function trace(ctx,script,path,family,property,entries=false) {
  const ctor=ctx.Temporal[family], proto=ctor.prototype;
  const descriptor=Object.getOwnPropertyDescriptor(proto,property);
  const helper=read(ctx,"assert"), events=[];
  const wrap=(target,name,apply)=>{target[name]=new Proxy(target[name],{apply});};
  wrap(ctor,"from",(fn,self,args)=>{
    assert.equal(self,ctor,path);
    assert.equal(args.length,1,path);
    const v=Reflect.apply(fn,self,args);
    events.push(["from",v,args[0]]);
    return v;
  });
  Object.defineProperty(proto,property,{...descriptor,get:new Proxy(descriptor.get,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      const x=Reflect.apply(fn,self,args);
      events.push(["getter",self,x]);
      return x;
    }
  })});
  if (entries) {
    const object=read(ctx,"Object");
    wrap(object,"entries",(fn,self,args)=>{
      assert.equal(self,object,path);
      assert.equal(args.length,1,path);
      const result=Reflect.apply(fn,self,args);
      events.push(["entries",args[0],result]);
      return result;
    });
  }
  wrap(read(ctx,"Array").prototype,"includes",(fn,self,args)=>{
    assert.equal(args.length,1,path);
    const result=Reflect.apply(fn,self,args);
    events.push(["includes",self,args[0],result]);
    return result;
  });
  wrap(helper,"sameValue",(fn,self,args)=>{
    assert.equal(self,helper,path);
    events.push(["assert",...args]);
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:3000});
  return {proto,events};
}

// Keep the selected getter, receiver, table search and assertion
// together. The unmodified run above this pass also checks completion.
export function observeCycle(row,source,script,original,ctx) {
  const {path}=row;
  const {family,property,calendar,compact}=cycleInfo(path);
  const bounds=source.match(/\bfor\s*\(\s*var\s+year\s*=\s*(\d+)\s*;\s*year\s*<\s*(\d+)\s*;\s*year\+\+\s*\)/);
  assert.ok(bounds,path);
  const first=Number(bounds[1]),stop=Number(bounds[2]);
  assert.ok(first<stop && stop<=10000 && stop-first<=128,path);
  assert.equal(read(original,"year"),stop,path);
  assert.equal(read(original,"calendar"),calendar,path);
  const hasTable=calendar!=="islamic-umalqura" || property!=="monthsInYear";
  const table=hasTable?Array.from(read(original,"leapYears")):undefined;
  const {proto,events}=trace(ctx,script,path,family,property);
  assert.equal(read(ctx,"year"),stop,path);
  assert.equal(read(ctx,"calendar"),calendar,path);
  const leap=hasTable?read(ctx,"leapYears"):undefined;
  if (hasTable) assert.deepEqual(Array.from(leap),table,path);
  const seen=new Set();
  let i=0;
  for (let y=first;y<stop;y++) {
    const [name,v,bag]=events[i++];
    assert.equal(name,"from",path);
    assert.equal(Object.getPrototypeOf(v),proto,path);
    assert.ok(!seen.has(v),path);
    seen.add(v);
    const input={year:y,month:1,calendar};
    if (family!=="PlainYearMonth") input.day=1;
    if (!compact && (family==="PlainDateTime" || family==="ZonedDateTime"))
      Object.assign(input,{hour:12,minute:34});
    if (family==="ZonedDateTime") input.timeZone="UTC";
    assert.deepEqual({...bag},input,path);
    verifyDate(v,family,calendar,path,compact);
    assert.equal(v.year,y,path);
    assert.equal(v.month,1,path);
    if (family!=="PlainYearMonth") assert.equal(v.day,1,path);
    const plan=validateYear(calendar,y);
    const expected=measure(plan,property,calendar);
    const [key,receiver,x]=events[i++];
    assert.equal(key,"getter",path);
    assert.equal(receiver,v,path);
    assert.equal(x,expected,path);
    if (hasTable) {
      const [lookup,xs,value,hit]=events[i++];
      assert.equal(lookup,"includes",path);
      assert.equal(xs,leap,path);
      assert.equal(value,y,path);
      assert.equal(hit,measure(plan,"inLeapYear",calendar),path);
    }
    assert.deepEqual(events[i++],["assert",expected,expected],path);
  }
  assert.equal(i,events.length,path);
}

const yearTable=/^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/daysInYear\/basic-(chinese|dangi|hebrew)\.js$/;
export const yearTableProfile=path=>yearTable.test(path)?"temporalYearTable":undefined;

function yearGlobals(ctx,calendar,path) {
  assert.equal(read(ctx,"calendar"),calendar,path);
  const source=read(ctx,"sampleData");
  const entries=Object.entries(source);
  const start=calendar==="hebrew"?5730:1969;
  assert.equal(entries.length,80,path);
  for (const [i,[key,days]] of entries.entries()) {
    assert.equal(key,String(start+i),path);
    assert.equal(days,measure(validateYear(calendar,start+i),"daysInYear",calendar),path);
  }
  assert.equal(read(ctx,"globalThis.year"),entries.at(-1)[0],path);
  assert.equal(read(ctx,"globalThis.days"),entries.at(-1)[1],path);
  return {source,entries};
}

export function observeYearTable(row,script,original,ctx) {
  const {path}=row;
  const [,family,calendar]=yearTable.exec(path);
  const baseline=yearGlobals(original,calendar,path);
  const {proto,events}=trace(ctx,script,path,family,"daysInYear",true);
  const {source,entries}=yearGlobals(ctx,calendar,path);
  assert.deepEqual(entries,baseline.entries,path);
  const [head,self,pairs]=events[0];
  assert.equal(head,"entries",path);
  assert.equal(self,source,path);
  assert.deepEqual(Array.from(pairs,pair=>Array.from(pair)),entries,path);
  const objects=new Set(pairs);
  assert.equal(objects.size,entries.length,path);
  let i=1;
  for (const [year,days] of entries) {
    const [op,value,bag]=events[i++];
    assert.equal(op,"from",path);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!objects.has(value) && !objects.has(bag) && value!==bag,path);
    objects.add(value);
    objects.add(bag);
    const fields={year,month:1,calendar};
    if (family!=="PlainYearMonth") fields.day=1;
    if (family==="PlainDateTime" || family==="ZonedDateTime") Object.assign(fields,{hour:12,minute:34});
    if (family==="ZonedDateTime") fields.timeZone="UTC";
    assert.deepEqual(Object.keys(bag),Object.keys(fields),path);
    assert.deepEqual({...bag},fields,path);
    verifyDate(value,family,calendar,path);
    assert.equal(value.year,Number(year),path);
    assert.equal(value.month,1,path);
    if (family!=="PlainYearMonth") assert.equal(value.day,1,path);
    const [getter,receiver,count]=events[i++];
    assert.equal(getter,"getter",path);
    assert.equal(receiver,value,path);
    assert.equal(count,days,path);
    const extra=calendar==="hebrew"?["days in year "+year]:[];
    assert.deepEqual(events[i++],["assert",days,days,...extra],path);
  }
  assert.equal(i,events.length,path);
}
