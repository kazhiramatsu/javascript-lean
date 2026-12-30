import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/date-constructor-not-called.js","39e1f5b0a8a10145f7fd51a78cd96a8beb6228a71e8a50e108d8f8114c46a9f5"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/date-constructor-not-called.js","869ee9e2043220de6b33aea56d9ca7ff5b5f5e95b3129662cd5e69e38de3dd18"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/argument-date-string.js","5459c78471ce5bc12550b4d81454dc00b124a5451acd1bf718b99749b5f68b1b"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/argument-date-string.js","fe699c3315f43febf71f1c67f07caaccd2e1dea77fca00c0eb4d9549685b89ba"]
]);
const input="2017-11-10T14:09:00.000Z";
const epoch=(47*365+12+304+9)*86400000+(14*60+9)*60000;
export const intlDateStringSite=path=>files.has(path);
function methodOf(path) {
  assert.ok(files.has(path),path);
  return path.split("/").at(-2);
}
const pairOf=path=>methodOf(path).startsWith("formatRange");
export function intlDateStringMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateString",path);
  assert.equal(row.sha256,files.get(path),path);
  const features=pairOf(path)?["Intl.DateTimeFormat-formatRange"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
export function preflightIntlDateString(ctx,path) {
  const method=methodOf(path),date=ctx.Date.prototype;
  const d=Object.getOwnPropertyDescriptor(ctx.Intl.DateTimeFormat.prototype,method);
  assert.equal(typeof (method==="format"?d.get:d.value),"function",path);
  assert.equal(typeof date[ctx.Symbol.toPrimitive],"function",path);
  assert.equal(typeof date.valueOf,"function",path);
  return pairOf(path)?3:2;
}

export function traceIntlDateString(ctx,script,path) {
  const count=preflightIntlDateString(ctx,path);
  const DF=ctx.Intl.DateTimeFormat,D=ctx.Date,method=methodOf(path),pair=pairOf(path);
  const undo=[],errors=new Set();
  let dtf,date,phase="new",done=0;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function invoke(fn,self,args) {
    assert.equal(phase,"try",path);
    assert.equal(self,dtf,path);
    assert.equal(args.length,pair?2:1,path);
    assert.equal(args[done],input,path);
    if(pair) assert.equal(args[1-done],date,path);
    phase=pair?"hint":"number";
    try { Reflect.apply(fn,self,args); }
    catch(error) {
      assert.equal(phase,"number",path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      phase="caught";
      throw error;
    }
    assert.fail(path+" formatted the ISO string");
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(phase,"new",path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,0,path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      phase="date";
      return dtf;
    }});
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.equal(phase,"date",path);
      assert.equal(target,ctx.Date,path);
      assert.deepEqual(Array.from(args),[input],path);
      date=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(date),D.prototype,path);
      assert.equal(Reflect.apply(D.prototype.getTime,date,[]),epoch,path);
      phase="object";
      return date;
    }});
    hook(D.prototype,ctx.Symbol.toPrimitive,{apply(fn,self,args) {
      assert.equal(phase,"hint",path);
      assert.equal(self,date,path);
      assert.deepEqual(Array.from(args),["number"],path);
      phase="valueOf";
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,epoch,path);
      assert.equal(phase,"value",path);
      phase="number";
      return result;
    }});
    hook(D.prototype,"valueOf",{apply(fn,self,args) {
      assert.equal(phase,"valueOf",path);
      assert.equal(self,date,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,epoch,path);
      phase="value";
      return result;
    }});
    hook(D.prototype,"toString",{apply(){assert.fail(path+" unexpected Date string coercion");}});
    watchDateMethod(undo,DF,method,()=>dtf,invoke,path);
    hook(ctx.assert,"notSameValue",{apply(fn,self,args) {
      assert.equal(phase,"object",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],date,path);
      assert.ok(Number.isNaN(args[1]),path);
      const result=Reflect.apply(fn,self,args);
      phase="call";
      return result;
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(phase,"call",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      phase="try";
      const result=Reflect.apply(fn,self,args);
      assert.equal(phase,"caught",path);
      phase="call"; done++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"call",path);
    assert.equal(done,count-1,path);
    assert.equal(errors.size,done,path);
    assert.equal(Reflect.apply(D.prototype.getTime,date,[]),epoch,path);
    return done+1;
  } finally {
    for(const restore of undo) restore();
  }
}
