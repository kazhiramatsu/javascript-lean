import { observeZoneFailure } from "./intl-named-zone.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/timezone-not-canonicalized.js","54e16be11bf11bf91a14ae48aedffc40a9f80d4f3a4acb1cd3bbddbca60595c6"]
]);
const older="Asia/Calcutta",current="Asia/Kolkata";
const ids=[older,current];
const pattern="January 1, 1970 at 5:30 AM India Standard Time";
const fields={timeZoneName:"long",year:"numeric",month:"long",day:"numeric",hour:"numeric",minute:"numeric"};

export const intlClockAliasSite=path=>files.has(path);
export function intlClockAliasMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlClockAlias",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["canonical-tz"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlClockAliasMessage='Expected SameValue(«"Asia/Calcutta"», «"Asia/Kolkata"») to be true';

function failure(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:3500}),e=>{
    assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
    assert.equal(e.constructor,ctx.Test262Error,path);
    assert.equal(e.message,intlClockAliasMessage,path);
    if(origin) assert.equal(e,origin(),path);
    return true;
  },path);
}

export function observeIntlClockAlias(row,script,fresh) {
  const {path}=row;
  intlClockAliasMetadata(row,"intlClockAlias");
  const untouched=fresh();
  failure(untouched,script,path);
  const ctx=fresh(),undo=[],DF=ctx.Intl.DateTimeFormat;
  assert.notEqual(ctx,untouched,path);
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  const opts=[],owners=[],methods=[],records=[],names=[],printed=[];
  let phase="ctor",checked=0,origin;
  function step(before,after) {
    assert.equal(phase,before,path);
    phase=after;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("ctor","enter");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.ok(!opts.includes(args[1]),path);
      const probe=checkedDateOptions(ctx,path,args[1],{...fields,timeZone:ids[opts.length]});
      opts.push(args[1]);
      const out=Reflect.construct(fn,[args[0],probe.proxy],target);
      probe.at(dateOptionKeys.length);
      assert.equal(Object.getPrototypeOf(out),DF.prototype,path);
      assert.ok(!owners.includes(out),path);
      owners.push(out);
      step("enter",owners.length===2?"resolve":"ctor");
      return out;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      step("resolve","read");
      assert.equal(self,owners[records.length],path);
      assert.equal(args.length,0,path);
      const r=Reflect.apply(fn,self,args);
      assert.ok(!records.includes(r),path);
      records.push(r);
      assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
      assert.deepEqual({...r},{locale:"en",calendar:"gregory",numberingSystem:"latn",timeZone:older,
        hourCycle:"h12",hour12:true,year:"numeric",month:"long",day:"numeric",
        hour:"numeric",minute:"2-digit",timeZoneName:"long"},path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(r,"timeZone"),
        {value:older,writable:true,enumerable:true,configurable:true},path);
      return new Proxy(r,{get(t,key,receiver) {
        assert.equal(key,"timeZone",path);
        const value=Reflect.get(t,key,receiver);
        names.push(value);
        step("read",names.length===2?"getter":"resolve");
        return value;
      }});
    }});
    const d=Object.getOwnPropertyDescriptor(DF.prototype,"format");
    Object.defineProperty(DF.prototype,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
      step("getter","format");
      assert.equal(self,owners[methods.length],path);
      assert.equal(args.length,0,path);
      const method=Reflect.apply(fn,self,args);
      assert.ok(!methods.includes(method),path);
      methods.push(method);
      return new Proxy(method,{apply(bound,that,argv) {
        step("format","clock");
        assert.equal(that,self,path);
        assert.deepEqual(Array.from(argv),[0],path);
        const out=Reflect.apply(bound,that,argv);
        assert.equal(out,pattern,path);
        printed.push(out);
        step("clock",printed.length===2?"assert":"getter");
        return out;
      }});
    }})});
    undo.unshift(()=>Object.defineProperty(DF.prototype,"format",d));
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      step("assert","compare");
      assert.equal(self,ctx.assert,path);
      const expected=checked===0?printed:[names[checked-1],ids[checked-1]];
      assert.deepEqual(Array.from(args),expected,path);
      try {
        const out=Reflect.apply(fn,self,args);
        step("compare","assert");
        checked++;
        return out;
      } catch(e) {
        assert.equal(checked,2,path);
        origin=e;
        step("compare","failed");
        throw e;
      }
    }});
    failure(ctx,script,path,()=>origin);
    assert.deepEqual([phase,checked,names,printed],["failed",2,[older,older],[pattern,pattern]],path);
    return 1;
  } finally {
    for(const f of undo) f();
  }
}

export function checkIntlClockAlias(row,source,harness) {
  return observeZoneFailure(row,source,harness,observeIntlClockAlias);
}
