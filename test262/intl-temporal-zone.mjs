import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-resolved-time-zone.js","46b0e3f122d7e8dc2cb5edddbed8407ff10cd4bdcbf1e971e433c65230ae14a4"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-resolved-time-zone.js","e8a03699a09fa810410e1625eeb7afe49c4464f9d8f961aec9822dbc3b988305"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-resolved-time-zone.js","ffadc9d589be1252123a0851d5b1a200d21e4b956d0775d7b7be1503560aee08"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-resolved-time-zone.js","bde271b1b25659677fd88eeeb96d946b9ae97454a81756c7f47a769284cd10ca"]
]);

function shape(path) {
  assert.ok(files.has(path),path);
  const method=path.split("/").at(-2),parts=method.endsWith("ToParts");
  return {method,parts,range:method.startsWith("formatRange"),
    profile:parts?"intlTemporalZoneParts":"intlTemporalZone"};
}

export const intlTemporalZoneSite=path=>files.has(path);
export function intlTemporalZoneMetadata(row,profile) {
  const {path}=row,{parts,range,profile:expected}=shape(path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,expected,path);
  const includes=parts?["deepEqual.js"]:[];
  const features=range?["Temporal","Intl.DateTimeFormat-formatRange"]:["Temporal"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const sep="\u2009\u2013\u2009";
const colon=["literal",":"],slash=["literal","/"];
const fields=(rows,source)=>rows.map(([type,value])=>source?{type,value,source}:{type,value});
const mark=[{type:"literal",value:sep,source:"shared"}];

function control(range,dates) {
  if(dates) {
    const stamp=year=>[["month","1"],slash,["day","2"],slash,["year",year]];
    return [...fields(stamp("70"),"startRange"),...mark,...fields(stamp("71"),"endRange")];
  }
  const at=minute=>[["hour","12"],colon,["minute",minute]];
  const period=[["literal"," "],["dayPeriod","AM"]];
  if(!range) return fields(at("00").concat(period));
  return [...fields(at("00"),"startRange"),...mark,...fields(at("01"),"endRange"),
    ...fields(period,"shared")];
}

function clock(hour) {
  return [["hour",String((hour+11)%12+1)],colon,["minute","30"],colon,
    ["second","45"],["literal"," "],["dayPeriod",hour<12?"AM":"PM"]];
}
const body=[
  ["PlainDate","plain date",[2021,8,4],[2021,8,5]],
  ["PlainDateTime","plain datetime",[2021,8,4,0,30,45,123,456,789],[2021,8,4,23,30,45,123,456,789]],
  ["PlainMonthDay","plain month-day",[8,4,"gregory"],[8,5,"gregory"]],
  ["PlainTime","plain time",[0,30,45,123,456,789],[23,30,45,123,456,789]],
  ["PlainYearMonth","plain year-month",[2021,8,"gregory"],[2021,9,"gregory"]]
];

function date(name,values) {
  const [a,b,c]=values;
  const month=n=>["month",String(n)],day=n=>["day",String(n)],year=n=>["year",String(n)];
  if(name==="PlainTime") return [];
  if(name==="PlainMonthDay") return [month(a),slash,day(b)];
  if(name==="PlainYearMonth") return [month(b),slash,year(a)];
  return [month(b),slash,day(c),slash,year(a)];
}
function block(name,values,source) {
  const d=date(name,values);
  if(name==="PlainTime") return fields(clock(values[0]),source);
  if(name==="PlainDateTime") return fields([...d,["literal",", "],...clock(values[3])],source);
  return fields(d,source);
}
function plan(range) {
  const jobs=[];
  for(const [name,note,l,r] of body) {
    const twice=name==="PlainTime"||name==="PlainDateTime";
    if(range) {
      const pair=name==="PlainDateTime"?
        [...fields([...date(name,l),["literal",", "]],"shared"),
         ...fields(clock(l[3]),"startRange"),...mark,...fields(clock(r[3]),"endRange")]:
        [...block(name,l,"startRange"),...mark,...block(name,r,"endRange")];
      jobs.push({name,inputs:[l,r],message:note+"s",rows:pair});
    } else {
      jobs.push({name,inputs:[l],message:note+(twice?" close to beginning of day":""),rows:block(name,l)});
      if(twice) jobs.push({name,inputs:[r],message:note+" close to end of day",rows:block(name,r)});
    }
  }
  return jobs;
}

function inspect(ctx,rows,expected,path) {
  assert.equal(Object.getPrototypeOf(rows),ctx.Array.prototype,path);
  assert.equal(rows.length,expected.length,path);
  for(const [i,e] of expected.entries()) {
    const item=rows[i];
    assert.equal(Object.getPrototypeOf(item),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(item),Object.keys(e),path);
    for(const k of Object.keys(e)) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(item,k),
        {value:e[k],writable:true,enumerable:true,configurable:true},path);
    }
  }
}

// The lookup receiver and callback order belong to the original find.
// This instance-local wrapper removes itself before invoking find.
function sample(rows,dates,step,path) {
  Object.defineProperty(rows,"find",{configurable:true,value:new Proxy(rows.find,{apply(fn,self,args) {
    step("find","samples");
    assert.equal(self,rows,path);
    assert.equal(args.length,1,path);
    delete self.find;
    let count=0;
    const predicate=new Proxy(args[0],{apply(cb,that,argv) {
      const [item,i,array]=argv;
      assert.equal(that,undefined,path);
      assert.equal(argv.length,3,path);
      assert.equal(array,rows,path);
      assert.equal(i,count++,path);
      assert.equal(item,rows[i],path);
      const out=Reflect.apply(cb,that,argv);
      const expected=item.type==="literal"&&(dates?item.source==="shared":rows[i+1].type==="dayPeriod");
      assert.equal(out,expected,path);
      return out;
    }});
    const value=Reflect.apply(fn,self,[predicate]);
    assert.equal(value,rows[count-1],path);
    assert.equal(value.value,dates?sep:" ",path);
    assert.equal(count,dates?6:rows.length-1,path);
    step("samples","formatter");
    return value;
  }})});
}

// The first pass is untouched. The fresh second realm checks the helper
// observations, all receivers, data fields, positional arguments and
// assertion operands. UTC is a precondition for the helper Date values.
export function observeIntlTemporalZone(row,script,ctx) {
  const {path}=row,{method,parts,range,profile}=shape(path);
  intlTemporalZoneMetadata(row,profile);
  const DF=ctx.Intl.DateTimeFormat,controls=range?2:1;
  const sampleMethod=range?"formatRangeToParts":"formatToParts";
  const jobs=plan(range),undo=[],seen=new Set(),made=new Set();
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  let instance,inputs=[],answer,count=0,state="formatter",which=-1;
  function step(before,after) {
    assert.equal(state,before,path);
    state=after;
  }
  function invoke(key,fn,self,args) {
    if(which<controls) {
      step("legacy","find");
      assert.equal(self,instance,path);
      assert.equal(key,sampleMethod,path);
      const dates=which===1;
      assert.deepEqual(Array.from(args),dates?[86400000,31622400000]:range?[0,86400]:[0],path);
      const rows=Reflect.apply(fn,self,args);
      inspect(ctx,rows,control(range,dates),path);
      sample(rows,dates,step,path);
      return rows;
    }
    step("format","assert");
    assert.equal(key,method,path);
    assert.equal(self,instance,path);
    assert.equal(args.length,inputs.length,path);
    for(let i=0;i<inputs.length;i++) assert.equal(args[i],inputs[i],path);
    answer=Reflect.apply(fn,self,args);
    if(parts) inspect(ctx,answer,jobs[count].rows,path);
    else assert.equal(answer,jobs[count].rows.map(r=>r.value).join(""),path);
    return answer;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      const opts=[{timeStyle:"short"},...(range?[{dateStyle:"short"}]:[]),{timeZone:"Pacific/Apia"}][++which];
      step("formatter",which<controls?"legacy":"input");
      assert.ok(opts,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual({...args[1]},opts,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(opts),path);
      instance=Reflect.construct(fn,args,target);
      assert.ok(!seen.has(instance),path);
      seen.add(instance);
      const r=instance.resolvedOptions();
      assert.deepEqual([r.locale,r.calendar,r.numberingSystem,r.timeZone,r.dateStyle,r.timeStyle],
        ["en-US","gregory","latn",opts.timeZone??"UTC",opts.dateStyle,opts.timeStyle],path);
      if(opts.timeStyle) assert.equal(r.hourCycle,"h12",path);
      return instance;
    }});
    for(const [name] of body) hook(ctx.Temporal,name,{construct(fn,args,target) {
      const job=jobs[count];
      step("input","construct");
      assert.equal(name,job.name,path);
      assert.equal(target,ctx.Temporal[name],path);
      assert.deepEqual(Array.from(args),job.inputs[inputs.length],path);
      const input=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(input),fn.prototype,path);
      if(name!=="PlainTime") assert.equal(input.calendarId,args.includes("gregory")?"gregory":"iso8601",path);
      assert.ok(!made.has(input),path);
      made.add(input);
      inputs.push(input);
      step("construct",inputs.length===job.inputs.length?"format":"input");
      return input;
    }});
    for(const key of new Set([sampleMethod,method])) {
      watchDateMethod(undo,DF,key,()=>instance,(fn,self,args)=>invoke(key,fn,self,args),path);
    }
    hook(ctx.assert,parts?"deepEqual":"sameValue",{apply(fn,self,args) {
      step("assert","compare");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],answer,path);
      if(parts) {
        assert.notEqual(args[1],answer,path);
        inspect(ctx,args[1],jobs[count].rows,path);
      } else assert.equal(args[1],answer,path);
      assert.equal(args[2],jobs[count].message,path);
      const out=Reflect.apply(fn,self,args);
      inputs=[];
      step("compare",++count===jobs.length?"complete":"input");
      return out;
    }});
    assert.equal(script.runInContext(ctx,{timeout:4500}),undefined,path);
    assert.equal(state,"complete",path);
    assert.deepEqual([count,seen.size,made.size],[jobs.length,controls+1,range?10:7],path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
