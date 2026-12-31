import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-format-with-era.js","5c32852e9e1d5857775bfefc2f9a37347f8925ac788a765c135730f871b3d027"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-format-with-era.js","9f1ae6f8e7daa53d8147d08407d34cf019760d5e27f6e5f2c95bfc72eb9199fb"]
]);
const families=["PlainDate","PlainYearMonth","PlainMonthDay","PlainTime","PlainDateTime","Instant"];
const data=value=>({value,enumerable:true,writable:true,configurable:true});

export const intlTemporalEraSite=path=>files.has(path);
export function intlTemporalEraMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalEra",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function inputs(index,right,pair) {
  switch(index) {
    case 0: return [2025,11,right?5:4,...(pair?["gregory"]:[])];
    case 1: return [2025,right?12:11,"gregory"];
    case 2: return [11,right?14:4,"gregory"];
    case 3: return [right?17:14,46];
    case 4: return pair?[2025,11,right?15:4,14,right?47:16,0,0,0,0,"gregory"]:[2025,11,4,14,46];
    case 5: return [right?1000000000n:0n];
    default: throw new Error("unexpected Temporal constructor");
  }
}

export function temporalEraOptions(ctx,args,utc,path) {
  assert.equal(args.length,2,path);
  const [locales,bag]=args;
  assert.equal(Object.getPrototypeOf(locales),ctx.Array.prototype,path);
  assert.deepEqual(Reflect.ownKeys(locales),["0","length"],path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(locales,"0"),data("en"),path);
  assert.equal(locales.length,1,path);
  assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(bag),utc?["era","timeZone"]:["era"],path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(bag,"era"),data("narrow"),path);
  if(utc) assert.deepEqual(Object.getOwnPropertyDescriptor(bag,"timeZone"),data("UTC"),path);
}

// Build independent plain records by index. Reading the instrumented
// iterator here would add visits to the very trace being checked.
function partition(ctx,xs,pair,path) {
  assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
  assert.ok(Array.isArray(xs)&&xs.length>0,path);
  assert.deepEqual(Reflect.ownKeys(xs),Array.from({length:xs.length},(_,i)=>String(i)).concat("length"),path);
  return Array.from({length:xs.length},(_,i)=>{
    const x=xs[i],keys=pair?["type","value","source"]:["type","value"];
    assert.deepEqual(Object.getOwnPropertyDescriptor(xs,i),data(x),path);
    assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(x),keys,path);
    for(const k of keys) {
      assert.equal(typeof x[k],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),data(x[k]),path);
    }
    if(pair) assert.ok(["startRange","endRange","shared"].includes(x.source),path);
    return {type:x.type,value:x.value,...(pair?{source:x.source}:{})};
  });
}

export function temporalEraLocal(formatter,path) {
  const o=formatter.resolvedOptions();
  assert.match(o.locale,/^en(?:-US)?$/,path);
  assert.deepEqual([o.calendar,o.numberingSystem,o.timeZone],["gregory","latn","UTC"],path);
}

// This lane observes only the two parts programs. Their for-of body
// reads type, conditionally reads value and stops at the first A-era.
// No premise requires month or hour fields on an era-bearing record.
export function observeIntlTemporalEra(row,script,ctx) {
  const {path}=row,method=path.split("/").at(-2);
  intlTemporalEraMetadata(row,"intlTemporalEra");
  const pair=method==="formatRangeToParts",arity=pair?2:1,DF=ctx.Intl.DateTimeFormat;
  const undo=[],seen=new Set(),given=[];
  let formatter,index=0,scanning,visits=0;
  const hook=(obj,key,trap)=>hookNumberUnit(undo,obj,key,trap,path);
  const fresh=x=>{assert.ok(!seen.has(x),path);seen.add(x);};
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target){
      assert.equal(formatter,undefined,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      temporalEraOptions(ctx,args,false,path);
      formatter=Reflect.construct(fn,args,target);
      temporalEraLocal(formatter,path);
      return formatter;
    }});
    for(const name of families) hook(ctx.Temporal,name,{construct(fn,args,target){
      assert.ok(formatter,path);
      assert.equal(scanning,undefined,path);
      assert.equal(name,families[index],path);
      assert.equal(target,ctx.Temporal[name],path);
      assert.ok(given.length<arity,path);
      assert.deepEqual(Array.from(args),inputs(index,!!given.length,pair),path);
      const result=Reflect.construct(fn,args,target);
      fresh(result);
      assert.equal(Object.getPrototypeOf(result),fn.prototype,path);
      if(index===5) assert.equal(result.epochNanoseconds,args[0],path);
      else if(index!==3) assert.equal(result.calendarId,args.at(-1)==="gregory"?"gregory":"iso8601",path);
      given.push(result);
      return result;
    }});
    hook(DF.prototype,method,{apply(fn,self,args){
      assert.equal(self,formatter,path);
      assert.equal(scanning,undefined,path);
      assert.equal(args.length,arity,path);
      assert.equal(given.length,arity,path);
      for(let i=0;i<arity;i++) assert.equal(args[i],given[i],path);
      const answer=Reflect.apply(fn,self,args);
      const rows=partition(ctx,answer,pair,path);
      const hit=rows.findIndex(x=>x.type==="era"&&x.value.startsWith("A"));
      const keep=index!==2&&index!==3;
      assert.equal(hit>=0,keep,path);
      if(!keep) assert.ok(rows.every(x=>x.type!=="era"),path);
      fresh(answer);
      scanning={result:answer,steps:hit>=0?hit+1:answer.length+1,iterated:false};
      return answer;
    }});
    hook(ctx.Array.prototype,Symbol.iterator,{apply(fn,self,args){
      const iterator=Reflect.apply(fn,self,args);
      if(!scanning||self!==scanning.result) return iterator;
      const active=scanning;
      assert.equal(args.length,0,path);
      assert.equal(active.iterated,false,path);
      active.iterated=true;
      assert.equal("return" in iterator,false,path);
      const next=iterator.next;
      Object.defineProperty(iterator,"next",{value:new Proxy(next,{apply(f,receiver,a){
        assert.equal(receiver,iterator,path);
        assert.equal(a.length,0,path);
        assert.equal(scanning,active,path);
        const result=Reflect.apply(f,receiver,a);
        assert.equal(result.done,visits===self.length,path);
        assert.equal(result.value,self[visits],path);
        ++visits;
        return result;
      }})});
      return iterator;
    }});
    hook(ctx,"assert",{apply(fn,self,args){
      assert.ok(scanning?.iterated,path);
      assert.equal(visits,scanning.steps,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(args[1],"formatting "+(index===5?"an ":"a ")+families[index]+" should work",path);
      const result=Reflect.apply(fn,self,args);
      ++index;
      given.length=0;
      scanning=undefined;
      visits=0;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(index,6,path);
    assert.equal(scanning,undefined,path);
    assert.equal(seen.size,6*arity+6,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
