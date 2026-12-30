import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRange/date-same-returns-single-date.js","ea8d5bd6435707239f6478be33eb535f269568d11f8d6e0f4539e7f7516e56ad"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/date-same-returns-single-date.js","dd9d92758dc1526a27235ea24e8d0fede9421212fcf3dc2f7e45b755fae4471f"]
]);
export const intlDateCollapseSite=path=>files.has(path);
export function intlDateCollapseMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateCollapse",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-formatRange"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const options=[
  {year:"numeric",month:"short",day:"numeric"},
  {minute:"numeric",second:"numeric"},
  {month:"short",day:"numeric",minute:"numeric"},
  {dateStyle:"long",timeStyle:"short"}
];
const labels=["date options","time options","date-time options","dateStyle/timeStyle"];

const field=value=>({value,enumerable:true,writable:true,configurable:true});
function view(ctx,path,pair,result,objects) {
  assert.ok(Array.isArray(result)&&!objects.has(result),path);
  assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
  assert.ok(result.length>0,path);
  objects.add(result);
  const keys=pair?["type","value","source"]:["type","value"];
  const rows=[];
  for(let i=0;i<result.length;i++) {
    const entry=result[i];
    assert.equal(Object.getPrototypeOf(entry),ctx.Object.prototype,path);
    assert.ok(!objects.has(entry),path);
    objects.add(entry);
    assert.deepEqual(Reflect.ownKeys(entry),keys,path);
    const row={};
    for(const key of keys) {
      row[key]=entry[key];
      assert.equal(typeof entry[key],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(entry,key),field(entry[key]),path);
    }
    if(pair) assert.equal(row.source,"shared",path);
    assert.notEqual(row.type,"fractionalSecond",path);
    rows.push([row.type,row.value]);
  }
  return rows;
}


// Public, independent sample. It cannot expose the implementation's internal pattern table.
export function preflightIntlDateCollapse(ctx,path) {
  assert.ok(files.has(path),path);
  const left=new ctx.Date(2019,7,10,6,12,7,456),right=new ctx.Date(2019,7,10,6,12,7,478);
  assert.equal(left.getTime(),ctx.Date.UTC(2019,7,10,6,12,7,456),path);
  assert.equal(right.getTime(),left.getTime()+22,path);
  const objects=new Set();
  for(const choice of options) {
    const dtf=new ctx.Intl.DateTimeFormat("en",choice);
    const r=dtf.resolvedOptions();
    assert.deepEqual([r.locale,r.calendar,r.timeZone,r.fractionalSecondDigits],
      ["en","gregory","UTC",undefined],path);
    const both=view(ctx,path,true,dtf.formatRangeToParts(left,right),objects);
    assert.deepEqual(both,view(ctx,path,false,dtf.formatToParts(left),objects),path);
  }
  return options.length*2;
}

export function traceIntlDateCollapse(ctx,script,path) {
  const count=preflightIntlDateCollapse(ctx,path);
  const DF=ctx.Intl.DateTimeFormat,DP=ctx.Date.prototype;
  const parts=path.includes("/formatRangeToParts/");
  const dates=[],undo=[],objects=new Set(),queue=[],conversions=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let dtf,both,closed=0,tick=0,checks=0,gets=0;
  function invoke(fn,self,args) {
    const multi=tick%2===0;
    assert.equal(closed*2,tick-(tick%2),path);
    assert.equal(self,dtf,path);
    assert.ok(dtf!==undefined,path);
    assert.equal(args.length,multi?2:1,path);
    const first=closed<4?dates[0]:dates[1];
    assert.equal(args[0],first,path);
    if(multi) assert.equal(args[1],closed<4?first:dates[2],path);
    assert.equal(conversions.length,0,path);
    for(let i=0;i<args.length;i++) {
      conversions.push([ctx.Symbol.toPrimitive,args[i]],["valueOf",args[i]]);
    }
    const value=Reflect.apply(fn,self,args);
    assert.equal(conversions.length,0,path);
    const rows=parts?view(ctx,path,multi,value,objects):value;
    if(!parts) assert.equal(typeof rows,"string",path);
    if(multi) both=rows;
    else {
      assert.deepEqual(both,rows,path);
      if(parts) {
        queue.push([both.length,rows.length]);
        for(let i=0;i<rows.length;i++) {
          queue.push([both[i][0],rows[i][0],"type for entry "+i]);
          queue.push([both[i][1],rows[i][1],"value for entry "+i]);
        }
      } else queue.push([both,rows,"same output with "+labels[closed%4]]);
      closed++;
      dtf=undefined;
    }
    tick++;
    return value;
  }
  try {
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(target,ctx.Date,path);
      assert.equal(queue.length,0,path);
      assert.ok(dates.length<3,path);
      assert.equal(closed,dates.length===0?0:4,path);
      const add=dates.length===2?1:0;
      assert.deepEqual(Array.from(args),[2019,7,10,1,2,3,234+add],path);
      const value=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(value),DP,path);
      assert.ok(!dates.includes(value),path);
      assert.equal(value.getTime(),1565398923234+add,path);
      assert.ok(value.getTimezoneOffset()===0,path);
      dates.push(value);
      return value;
    }});
    for(const key of [ctx.Symbol.toPrimitive,"valueOf"]) hook(DP,key,{apply(fn,self,args) {
      const next=conversions.shift();
      assert.ok(next,path);
      assert.equal(next[0],key,path);
      assert.equal(next[1],self,path);
      assert.deepEqual(Array.from(args),key==="valueOf"?[]:["number"],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,self.getTime(),path);
      return value;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.ok(closed<count,path);
      assert.equal(dates.length,closed<4?1:3,path);
      assert.equal(dtf,undefined,path);
      assert.equal(queue.length,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      const choice=options[closed%4],bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),Object.keys(choice),path);
      for(const k of Object.keys(choice))
        assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),field(choice[k]),path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      assert.ok(!objects.has(dtf),path);
      objects.add(dtf);
      return dtf;
    }});
    hook(DF.prototype,parts?"formatRangeToParts":"formatRange",{apply:invoke});
    if(parts) hook(DF.prototype,"formatToParts",{apply:invoke});
    else {
      const p=DF.prototype,d=Object.getOwnPropertyDescriptor(p,"format");
      const get=new Proxy(d.get,{apply(fn,self,args) {
        assert.equal(self,dtf,path);
        assert.equal(args.length,0,path);
        assert.equal(tick,gets*2+1,path);
        gets++;
        return new Proxy(Reflect.apply(fn,self,args),{apply:invoke});
      }});
      Object.defineProperty(p,"format",{...d,get});
      undo.unshift(()=>Object.defineProperty(p,"format",d));
    }
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(queue.length>0,path);
      assert.deepEqual(Array.from(args),queue.shift(),path);
      checks++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.deepEqual([dates.length,closed,tick,gets,queue.length],
      [3,count,2*count,parts?0:count,0],path);
    assert.ok(parts?checks>=3*count:checks===count,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
