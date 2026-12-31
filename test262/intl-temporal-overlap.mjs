import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const cases=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-not-overlapping-options.js","5586711e924131be640ddfc43a3d94220bb64cc4aff0746b4b7863bd3bfe1ebe"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-not-overlapping-options.js","8c9a3226c003af112d17ad5be3aa0b7dca29a2aa0f38595b806451ca7a84b206"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-not-overlapping-options.js","83f04727446de3e851ca5a1e16c93dda1b3d4e12309ad6dd42129cc72e858182"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-not-overlapping-options.js","0439e55fe1d4592b333c1eeefca64e7e1845a7a557fc95ac85c192f81e7eb4e6"]
]);

export const intlTemporalOverlapSite=path=>cases.has(path);
export function intlTemporalOverlapMetadata(row,profile) {
  const {path}=row;
  assert.ok(cases.has(path),path);
  assert.equal(row.sha256,cases.get(path),path);
  assert.equal(profile,"intlTemporalOverlap",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const ms=1726773817847,ns=1726773817847000000n;
const names=["Date","Instant","PlainDateTime","PlainDate","PlainYearMonth","PlainMonthDay","PlainTime"];
const operands=[[ms],[ns],[2024,9,19,12,23,37,847],[2024,9,19],[2024,9],[9,19],[12,23,37,847]];
const zone="America/Vancouver";
const choices=[{dateStyle:"short"},{year:"numeric"},{day:"2-digit"},{timeStyle:"long"},
  {hour:"2-digit"},{month:"2-digit"},{month:"2-digit",hour:"2-digit"}];
const schedule=choices.flatMap((_,s)=>names.slice(0,s===5?1:7).map((_,k)=>({s,k})));
const field=value=>({value,enumerable:true,writable:true,configurable:true});

// Keys identify field projections. -1 means no matching fields.
// 7,8,9 are short year-month, short month-day and long time without a zone.
const projections=[
  [0,0,0,0,7,8,-1],
  [1,1,1,1,1,-1,-1],
  [2,2,2,2,-1,2,-1],
  [3,3,9,-1,-1,-1,9],
  [4,4,4,-1,-1,-1,4],
  [5],
  [6,6,6,5,5,5,4],
];

function local(ctx,path) {
  const f=new ctx.Intl.DateTimeFormat(undefined,{calendar:"iso8601",timeZone:zone,
    year:"numeric",month:"2-digit",day:"2-digit",hour:"2-digit",minute:"2-digit",second:"2-digit",
    fractionalSecondDigits:3,hourCycle:"h23"});
  const o=f.resolvedOptions();
  assert.match(o.locale,/^en(?:-US)?$/,path);
  assert.deepEqual([o.calendar,o.timeZone,o.numberingSystem],["iso8601",zone,"latn"],path);
  const fields=Object.fromEntries(Array.from(f.formatToParts(ms),p=>[p.type,p.value]));
  const values=["year","month","day","hour","minute","second","fractionalSecond"].map(k=>Number(fields[k]));
  assert.deepEqual(values,[2024,9,19,12,23,37,847],path);
  assert.equal(Date.UTC(2024,8,19,12,23,37,847)-ms,-7*3600000,path);
}

function partition(ctx,path,out,pair,fresh) {
  fresh(out);
  assert.equal(Object.getPrototypeOf(out),ctx.Array.prototype,path);
  assert.ok(Array.isArray(out)&&out.length>0&&out.length<=4096,path);
  assert.deepEqual(Reflect.ownKeys(out),Array.from({length:out.length},(_,i)=>String(i)).concat("length"),path);
  return Array.from({length:out.length},(_,i)=>{
    const p=out[i],keys=pair?["type","value","source"]:["type","value"];
    fresh(p);
    assert.deepEqual(Object.getOwnPropertyDescriptor(out,i),field(p),path);
    assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(p),keys,path);
    for(const k of keys) {
      assert.equal(typeof p[k],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(p,k),field(p[k]),path);
    }
    if(pair) assert.equal(p.source,"shared",path);
    return {type:p.type,value:p.value,...(pair?{source:p.source}:{})};
  });
}

export function observeIntlTemporalOverlap(row,script,ctx) {
  const {path}=row,method=path.split("/").at(-2);
  intlTemporalOverlapMetadata(row,"intlTemporalOverlap");
  local(ctx,path);
  const pair=method.startsWith("formatRange"),parts=method.endsWith("ToParts");
  const DT=ctx.Intl.DateTimeFormat,undo=[],inputs=[],seen=new Set(),displays=new Map();
  const constructors=[],exceptions=new Set();
  const hook=(target,key,trap)=>hookNumberUnit(undo,target,key,trap,path);
  const fresh=x=>{assert.ok(!seen.has(x),path);seen.add(x);};
  let converted=false,current,cursor=0,serial,expecting,thunk;
  let good=0,different=0,rejected=0,encoded=0;
  function ready() {
    assert.equal(serial,undefined,path);
    assert.equal(expecting,undefined,path);
  }
  function use(output) {
    assert.equal(typeof output,"string",path);
    const {s,k}=schedule[cursor++],id=projections[s][k];
    assert.ok(id>=0,path);
    const known=displays.has(id);
    if(known) assert.equal(output,displays.get(id),path);
    else displays.set(id,output);
    if(k===0) return;
    const unequal=(id===7||id===8||id===9&&s===3&&k===2);
    if(!unequal) assert.ok(known,path);
    const ref=unequal?s:id;
    const reference=displays.get(ref);
    if(unequal) assert.ok(output.length<reference.length,path);
    if(s===6&&k>=3) assert.equal(ref,k===6?4:5,path);
    expecting={output,reference,unequal};
  }
  function invoke(fn,self,args) {
    ready();
    const {s,k}=schedule[cursor];
    assert.equal(self,constructors[s],path);
    assert.equal(args.length,pair?2:1,path);
    assert.equal(args[0],inputs[k],path);
    if(pair) assert.equal(args[1],inputs[k],path);
    if(projections[s][k]===-1) {
      assert.equal(thunk?.index,cursor,path);
      assert.equal(thunk.error,undefined,path);
      try {Reflect.apply(fn,self,args);}
      catch(e) {
        assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
        assert.ok(!exceptions.has(e),path);
        exceptions.add(e);
        thunk.error=e;
        throw e;
      }
      assert.fail("expected a missing-field TypeError in "+path);
    }
    assert.equal(thunk,undefined,path);
    const out=Reflect.apply(fn,self,args);
    if(parts) serial={out,rows:partition(ctx,path,out,pair,fresh)};
    else use(out);
    return out;
  }
  try {
    hook(ctx,"BigInt",{apply(fn,self,args){
      assert.equal(converted,false,path);
      assert.equal(inputs.length,0,path);
      assert.deepEqual(Array.from(args),[ms],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,1726773817847n,path);
      assert.equal(result*1000000n,ns,path);
      converted=true;
      return result;
    }});
    for(const family of names) {
      const object=family==="Date"?ctx:ctx.Temporal;
      hook(object,family,{construct(fn,args,target){
        const k=inputs.length;
        assert.equal(converted,true,path);
        assert.equal(constructors.length,0,path);
        assert.equal(family,names[k],path);
        assert.equal(target,object[family],path);
        assert.deepEqual(Array.from(args),operands[k],path);
        const result=Reflect.construct(fn,args,target);
        fresh(result);
        assert.equal(Object.getPrototypeOf(result),fn.prototype,path);
        if(k===0) assert.equal(result.getTime(),ms,path);
        if(k===1) assert.equal(result.epochNanoseconds,ns,path);
        if(k>1&&k<6) assert.equal(result.calendarId,"iso8601",path);
        inputs.push(result);
        return result;
      }});
    }
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target){
      ready();
      assert.equal(inputs.length,7,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      const {s,k}=schedule[cursor];
      assert.equal(k,0,path);
      assert.equal(s,constructors.length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      const bag=args[1],expected={...choices[s],calendar:"iso8601",timeZone:zone};
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),Object.keys(expected),path);
      for(const key of Object.keys(expected))
        assert.deepEqual(Object.getOwnPropertyDescriptor(bag,key),field(expected[key]),path);
      current=Reflect.construct(fn,args,target);
      fresh(current);
      const o=current.resolvedOptions();
      assert.match(o.locale,/^en(?:-US)?$/,path);
      assert.deepEqual([o.timeZone,o.calendar,o.numberingSystem],[zone,"iso8601","latn"],path);
      constructors.push(current);
      return current;
    }});
    // Each distinct formatter has its own cached bound format function.
    if(method==="format") {
      const d=Object.getOwnPropertyDescriptor(DT.prototype,method),cache=new Map();
      Object.defineProperty(DT.prototype,method,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
        assert.equal(self,current,path);
        assert.equal(args.length,0,path);
        const original=Reflect.apply(fn,self,args);
        if(!cache.has(self)) cache.set(self,{original,wrapper:new Proxy(original,{apply:invoke})});
        assert.equal(original,cache.get(self).original,path);
        return cache.get(self).wrapper;
      }})});
      undo.unshift(()=>Object.defineProperty(DT.prototype,method,d));
    } else hook(DT.prototype,method,{apply:invoke});
    hook(ctx.JSON,"stringify",{apply(fn,self,args) {
      assert.ok(serial,path);
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],serial.out,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,JSON.stringify(serial.rows),path);
      serial=undefined;
      ++encoded;
      use(result);
      return result;
    }});
    for(const key of ["sameValue","notSameValue"]) hook(ctx.assert,key,{apply(fn,self,args) {
      assert.ok(expecting,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expecting.output,path);
      assert.equal(args[1],expecting.reference,path);
      assert.equal(typeof args[2],"string",path);
      assert.equal(key,expecting.unequal?"notSameValue":"sameValue",path);
      const result=Reflect.apply(fn,self,args);
      if(expecting.unequal) ++different;
      else ++good;
      expecting=undefined;
      return result;
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      ready();
      const {s,k}=schedule[cursor];
      assert.equal(projections[s][k],-1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(typeof args[2],"string",path);
      thunk={index:cursor};
      const result=Reflect.apply(fn,self,args);
      assert.ok(thunk.error,path);
      thunk=undefined;
      ++rejected;
      ++cursor;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:4200}),undefined,path);
    ready();
    assert.equal(cursor,schedule.length,path);
    assert.equal(displays.size,10,path);
    assert.deepEqual([constructors.length,inputs.length,exceptions.size],[7,7,11],path);
    assert.deepEqual([good,different,rejected,encoded],[22,3,11,parts?32:0],path);
    return good+different+rejected;
  } finally {
    for(const restore of undo) restore();
  }
}
