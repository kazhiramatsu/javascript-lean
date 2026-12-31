import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/bound-to-datetimeformat-instance.js","33c34256246477304426aa5b515fbc82c9e6b25933bcce66edb7ed5184bac359"],
  ["test/intl402/DateTimeFormat/prototype/format/exotic-options.js","3b3ab15cd23ef045d237b87524f8c7c06950049175cd59445df322df8c479afc"]
]);
const [matrix,exotic]=files.keys();
export const intlDateCaptureSite=path=>files.has(path);
export function intlDateCaptureMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateCapture",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const english={month:"long",day:"numeric"};
const locales=[undefined,"de","th-u-ca-gregory-nu-thai","en","ja-u-ca-japanese","ar-u-ca-islamicc-nu-arab"];
const options=[undefined,{hour12:false},{...english,hour:"2-digit",minute:"2-digit"}];
const descriptor=(value,normal=true)=>({value,writable:normal,enumerable:normal,configurable:normal});

function bag(ctx,path,actual,invocation) {
  if(path===matrix) {
    const expected=options[invocation%3];
    if(expected===undefined) {
      assert.equal(actual,undefined,path);
      return {proxy:undefined,at(){}};
    }
    return checkedDateOptions(ctx,path,actual,expected);
  }
  assert.ok(invocation>=0&&invocation<=2,path);
  const inherited=invocation===1;
  const fields=inherited?Object.getPrototypeOf(actual):actual;
  if(inherited) assert.deepEqual(Reflect.ownKeys(actual),[],path);
  assert.equal(Object.getPrototypeOf(fields),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(fields),["month","day"],path);
  for(const k of ["month","day"])
    assert.deepEqual(Object.getOwnPropertyDescriptor(fields,k),descriptor(english[k],invocation!==2),path);
  const sequence=[];
  return {proxy:new Proxy(Object.create(null),{get(_,k) {
    sequence.push(k);
    const result=Reflect.get(actual,k,actual);
    assert.equal(result,Object.hasOwn(english,k)?english[k]:undefined,path);
    return result;
  }}),at(n){assert.deepEqual(sequence,dateOptionKeys.slice(0,n),path);}};
}

export function observeIntlDateCapture(row,script,ctx) {
  intlDateCaptureMetadata(row,"intlDateCapture");
  const {path}=row;
  const grouped=path===matrix, DP=ctx.Date.prototype, FP=ctx.Intl.DateTimeFormat.prototype;
  const desc=Object.getOwnPropertyDescriptor(FP,"format");
  const count=grouped?18:3;
  const visits=grouped?6:1;
  const undo=[],dates=[],created=new Set(),closures=new Set(),queue=[];
  const variants=["baseline","inherited options","non-enumerable options"];
  let calls=0,gets=0,bodies=0,checks=0,converted=0,current,previous,baseline,captured,shadow;
  let parsed,converting,resolutions=0;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function invoke(fn,self,args) {
    assert.equal(fn,captured,path);
    assert.equal(self,grouped&&bodies%2===1?undefined:current,path);
    assert.equal(queue.length,0,path);
    assert.equal(gets,grouped?4*(calls-1)+2+Math.floor(bodies%6/2):calls,path);
    const date=dates[grouped?Math.floor(bodies%6/2):0];
    assert.equal(args.length,1,path);
    assert.equal(args[0],date,path);
    converting=date;
    const before=converted;
    const text=Reflect.apply(fn,self,args);
    converting=undefined;
    assert.equal(converted-before,2,path);
    assert.equal(typeof text,"string",path);
    if(grouped&&bodies%2===0) previous=text;
    else if(grouped) {
      assert.equal(previous,text,path);
      const l=locales[Math.floor((calls-1)/3)];
      const o=options[(calls-1)%3];
      queue.push([previous,text,"format function produces different result than format method for locales "+
        l+"; options: "+JSON.stringify(o)+"."]);
    } else if(calls===1) baseline=text;
    else {
      assert.equal(text,baseline,path);
      queue.push([text,baseline,variants[calls-1]+": formatting a PlainDate"]);
    }
    bodies++;
    return text;
  }
  try {
    hook(ctx.Date,grouped?"parse":"UTC",{apply(fn,self,args) {
      assert.equal(self,ctx.Date,path);
      assert.equal(parsed,undefined,path);
      assert.equal(dates.length,grouped?2:0,path);
      assert.deepEqual(Array.from(args),grouped?["1989-11-09T17:57:00Z"]:[2020,4,15],path);
      parsed=Reflect.apply(fn,self,args);
      assert.equal(parsed,grouped?Date.UTC(1989,10,9,17,57):Date.UTC(2020,4,15),path);
      return parsed;
    }});
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(target,ctx.Date,path);
      assert.ok(dates.length<(grouped?3:1),path);
      const now=grouped&&dates.length===0;
      const wanted=grouped&&dates.length===1?0:parsed;
      assert.deepEqual(Array.from(args),now?[]:[wanted],path);
      const date=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(date),DP,path);
      assert.ok(!dates.includes(date),path);
      const value=date.getTime();
      if(now) assert.ok(Number.isSafeInteger(value)&&Math.abs(value)<=8640000000000000,path);
      else assert.equal(value,wanted,path);
      dates.push(date);
      return date;
    }});
    for(const key of [ctx.Symbol.toPrimitive,"valueOf"]) hook(DP,key,{apply(fn,self,args) {
      assert.equal(key,converted%2===0?ctx.Symbol.toPrimitive:"valueOf",path);
      assert.equal(self,converting,path);
      assert.deepEqual(Array.from(args),converted%2===0?["number"]:[],path);
      converted++;
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,self.getTime(),path);
      return result;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(dates.length,grouped?3:1,path);
      assert.equal(args.length,2,path);
      assert.ok(calls<count,path);
      assert.equal(bodies,calls*visits,path);
      assert.equal(queue.length,0,path);
      const l=grouped?locales[Math.floor(calls/3)]:"en";
      if(grouped&&l!==undefined) {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),[l],path);
      } else assert.equal(args[0],l,path);
      const audit=bag(ctx,path,args[1],calls);
      current=Reflect.construct(fn,[args[0],audit.proxy],target);
      audit.at(dateOptionKeys.length);
      assert.equal(Object.getPrototypeOf(current),FP,path);
      assert.ok(!created.has(current),path);
      created.add(current);
      calls++;
      captured=undefined;
      return current;
    }});
    hook(FP,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(path,exotic);
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      assert.equal(calls,resolutions+2,path);
      const result=Reflect.apply(fn,self,args);
      for(const [key,value] of Object.entries(english)) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),descriptor(value),path);
        queue.push([result[key],value,variants[calls-1]+": "+key+" option"]);
      }
      resolutions++;
      return result;
    }});
    const get=new Proxy(desc.get,{apply(fn,self,args) {
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(typeof result,"function",path);
      if(captured===undefined) {
        assert.equal(gets,(calls-1)*(grouped?4:1),path);
        assert.ok(!closures.has(result),path);
        closures.add(result);
        captured=result;
        shadow=new Proxy(captured,{apply:invoke});
      } else assert.equal(result,captured,path);
      gets++;
      return shadow;
    }});
    Object.defineProperty(FP,"format",{...desc,get});
    undo.unshift(()=>Object.defineProperty(FP,"format",desc));
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(queue.length>0,path);
      assert.deepEqual(Array.from(args),queue.shift(),path);
      checks++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:5500}),undefined,path);
    assert.ok(parsed!==undefined,path);
    assert.deepEqual([calls,gets,bodies,converted,checks,resolutions,queue.length],
      [count,count*(grouped?4:1),count*visits,count*visits*2,grouped?54:6,grouped?0:2,0],path);
    return checks;
  } finally { for(const restore of undo) restore(); }
}
