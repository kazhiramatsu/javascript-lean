import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-ignore-timezone.js","c7f7974a948f006987f4c045e23f4810bcd29cc9744e58138eb35a96ede7bebe"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-ignore-timezone.js","d094b04237847bd500d4601bb199deb9e67d812b75b75a6e112039f155823caa"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-ignore-timezone.js","95d8c03782daf4fbd2f4cfe4e0e46445318bdaaafceabe314f18df8a42bee112"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-ignore-timezone.js","1c31e5c570d3a3a8b3c23addb7bc8d7b12ddd68912b9f56a7451c47ebb61aac9"]
]);

export const intlTemporalWallDifferenceSite=path=>files.has(path);
export function intlTemporalWallDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalWallDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const message="day is calculated correctly, ignoring the Pacific/Apia timezone";
export function intlTemporalWallDifferenceMessage(path) {
  assert.ok(files.has(path),path);
  return path.split("/").at(-2).endsWith("ToParts")?
    message+' Expected SameValue(«"31"», «"30"») to be true':message;
}
const families=["PlainDateTime","PlainDate","PlainTime"];
const inputs=["2011-12-30T12:00:00","2026-03-08T02:00:00"];
const zones=["Pacific/Apia","America/Los_Angeles"];
function local(dtf,zone,path) {
  const o=dtf.resolvedOptions();
  assert.deepEqual([o.locale,o.calendar,o.numberingSystem,o.dateStyle,o.timeStyle,o.hourCycle,o.timeZone],
    ["en-US","gregory","latn","short","short","h12",zone],path);
}

function pattern(i,end,shift) {
  const date=[["month",end?"3":"12"],["literal","/"],["day",end?"8":shift?"31":"30"],
    ["literal","/"],["year",end?"26":"11"]];
  const time=[["hour",end?"2":"12"],["literal",":"],["minute","00"],["literal"," "],
    ["dayPeriod",end?"AM":"PM"]];
  return i===1?date:i===2?time:[...date,["literal",", "],...time];
}

function output(i,pair,parts,end,shift) {
  const rows=pair?[...pattern(i,false,shift).map(p=>[...p,"startRange"]),
    ["literal","\u2009\u2013\u2009","shared"],...pattern(i,true,false).map(p=>[...p,"endRange"])]:
    pattern(i,end,shift);
  return parts?rows:rows.map(p=>p[1]).join("");
}

function inspect(ctx,value,answer,path) {
  if(typeof answer==="string") return assert.equal(value,answer,path);
  assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
  assert.equal(value.length,answer.length,path);
  assert.deepEqual(Reflect.ownKeys(value),[...answer.map((_,i)=>String(i)),"length"],path);
  for(const [j,want] of answer.entries()) {
    const row=value[j],keys=want.length===2?["type","value"]:["type","value","source"];
    assert.equal(Object.getPrototypeOf(row),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(row),keys,path);
    for(const [k,key] of keys.entries()) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(row,key),
        {value:want[k],writable:true,enumerable:true,configurable:true},path);
    }
  }
}

// Keep locale data and best-fit selection separate from the divergent
// gap behavior. These independent controls have no skipped local time.
// They exercise the complete UTC path, including the descending time pair.
function control(ctx,pair,method,parts,path) {
  const dtf=new ctx.Intl.DateTimeFormat("en-US",{dateStyle:"short",timeStyle:"short",timeZone:"UTC"});
  local(dtf,"UTC",path);
  for(const [i,end] of [[0,0],[0,1],[1,0],[2,1]]) {
    const values=inputs.map(t=>ctx.Temporal[families[i]].from(t));
    const actual=pair?dtf[method](...values):dtf[method](values[end]);
    inspect(ctx,actual,output(i,pair,parts,end,false),path);
  }
}

// Interpose on the single native find. The predicate's argument is
// destructured by the source, so record each field fetch and stop at day.
function watchFind(value,pair,step,path) {
  Object.defineProperty(value,"find",{configurable:true,value:new Proxy(value.find,{apply(fn,self,args) {
    step("find","callback");
    assert.equal(self,value,path);
    assert.equal(args.length,1,path);
    assert.equal(typeof args[0],"function",path);
    delete self.find;
    let seen=0;
    const predicate=new Proxy(args[0],{apply(cb,receiver,argv) {
      assert.equal(receiver,undefined,path);
      assert.equal(argv.length,3,path);
      const [item,index,owner]=argv;
      assert.equal(owner,value,path);
      assert.equal(index,seen++,path);
      assert.ok(index<=2,path);
      assert.equal(item,self[index],path);
      const fields=[];
      const monitored=new Proxy(item,{get(t,k,r){fields.push(k);return Reflect.get(t,k,r);}});
      const accepted=Reflect.apply(cb,receiver,[monitored,index,owner]);
      assert.deepEqual(fields,pair?["type","source"]:["type"],path);
      assert.equal(accepted,index===2,path);
      return accepted;
    }});
    const result=Reflect.apply(fn,self,[predicate]);
    assert.equal(seen,3,path);
    assert.equal(result,value[2],path);
    step("callback","assert");
    return result;
  }})});
}

export function observeIntlTemporalWallDifference(row,script,fresh) {
  const {path}=row,method=path.split("/").at(-2),pair=method.startsWith("formatRange"),
    parts=method.endsWith("ToParts");
  intlTemporalWallDifferenceMetadata(row,"intlTemporalWallDifference");
  function failed(ctx,origin) {
    assert.throws(()=>script.runInContext(ctx,{timeout:3000}),e=>
      Object.getPrototypeOf(e)===ctx.Test262Error.prototype&&
      e.message===intlTemporalWallDifferenceMessage(path)&&(!origin||origin()===e),path);
  }
  failed(fresh());
  const ctx=fresh(),undo=[],DF=ctx.Intl.DateTimeFormat,values=[],formatters=[];
  control(ctx,pair,method,parts,path);
  let state="input",caught;
  function step(expected,next) {
    assert.equal(state,expected,path);
    state=next;
  }
  try {
    for(const [i,name] of families.entries()) {
      const family=ctx.Temporal[name];
      hookNumberUnit(undo,family,"from",{apply(fn,self,args) {
        step("input",values.length===5?"formatter":"input");
        assert.equal(self,family,path);
        assert.equal(i,Math.floor(values.length/2),path);
        const end=values.length%2;
        assert.deepEqual(Array.from(args),[inputs[end]],path);
        const v=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(v),family.prototype,path);
        assert.ok(!values.includes(v),path);
        if(i!==2) assert.deepEqual([v.calendarId,v.year,v.month,v.day],
          end?["iso8601",2026,3,8]:["iso8601",2011,12,30],path);
        if(i!==1) assert.deepEqual([v.hour,v.minute,v.second,v.millisecond,v.microsecond,v.nanosecond],
          [end?2:12,0,0,0,0,0],path);
        values.push(v);
        return v;
      }},path);
    }
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("formatter",formatters.length?"invoke":"formatter");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      const zone=zones[formatters.length];
      assert.deepEqual(Reflect.ownKeys(args[1]),["dateStyle","timeStyle","timeZone"],path);
      assert.deepEqual({...args[1]},{dateStyle:"short",timeStyle:"short",timeZone:zone},path);
      const obj=Reflect.construct(fn,args,target);
      local(obj,zone,path);
      assert.ok(!formatters.includes(obj),path);
      formatters.push(obj);
      return obj;
    }},path);
    watchDateMethod(undo,DF,method,()=>formatters[0],(fn,self,args)=>{
      step("invoke",parts?"find":"includes");
      assert.equal(self,formatters[0],path);
      assert.equal(args.length,pair?2:1,path);
      for(let i=0;i<args.length;i++) assert.equal(args[i],values[i],path);
      const actual=Reflect.apply(fn,self,args);
      inspect(ctx,actual,output(0,pair,parts,0,true),path);
      if(parts) watchFind(actual,pair,step,path);
      return actual;
    },path);
    if(!parts) hookNumberUnit(undo,ctx.String.prototype,"includes",{apply(fn,self,args) {
      step("includes","assert");
      assert.equal(self,output(0,pair,false,0,true),path);
      assert.deepEqual(Array.from(args),["30"],path);
      const answer=Reflect.apply(fn,self,args);
      assert.equal(answer,false,path);
      return answer;
    }},path);
    hookNumberUnit(undo,parts?ctx.assert:ctx,parts?"sameValue":"assert",{apply(fn,self,args) {
      step("assert","checked");
      assert.deepEqual(Array.from(args),parts?["31","30",message]:[false,message],path);
      try {return Reflect.apply(fn,self,args);}
      catch(e) {caught=e;throw e;}
    }},path);
    failed(ctx,()=>caught);
    assert.equal(state,"checked",path);
    return 1;
  } finally {
    for(const undoOne of undo) undoOne();
  }
}
