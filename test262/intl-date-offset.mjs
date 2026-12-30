import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-invalid-offset-timezone.js","cabb32a534d56641393ee5e9b0c815e8a41a8b5fef3da39d0d76ef4481d1fce2"],
  ["test/intl402/DateTimeFormat/offset-timezone-no-unicode-minus-sign.js","87bef3505e0fb3f739f9d5a12b6d8058841c03df11879942f43d18d859eaf0ba"]
]);
export const intlDateOffsetSite=path=>files.has(path);
export function intlDateOffsetMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateOffset",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const dateOptionKeys=Object.freeze([
  "localeMatcher","calendar","numberingSystem","hour12","hourCycle","timeZone",
  "weekday","era","year","month","day","dayPeriod","hour","minute","second",
  "fractionalSecondDigits","timeZoneName","formatMatcher","dateStyle","timeStyle"
]);

export function checkedDateOptions(ctx,path,bag,record) {
  assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(bag),Object.keys(record),path);
  for(const [k,value] of Object.entries(record))
    assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),
      {value,writable:true,enumerable:true,configurable:true},path);
  const keys=[];
  const proxy=new Proxy(bag,{
    get(o,k,r) { keys.push(k); return Reflect.get(o,k,r); }
  });
  return {proxy,at(n){ assert.deepEqual(keys,dateOptionKeys.slice(0,n),path); }};
}

export function traceIntlDateOffset(ctx,script,path) {
  assert.ok(files.has(path),path);
  const explicit=path.endsWith("/offset-timezone-no-unicode-minus-sign.js");
  const count=explicit?3:23, undo=[], seen=new Set(), errors=new Set();
  let index=0, list, phase="loop";
  try {
    hookNumberUnit(undo,ctx.Array.prototype,"forEach",{
      apply(fn,self,args) {
        assert.equal(phase,"loop",path);
        assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"function",path);
        list=Array.from(self);
        assert.equal(list.length,count,path);
        for(const s of list) {
          assert.equal(typeof s,"string",path);
          assert.match(s,explicit?/^\u2212[0-9:]+$/:/^[+-][0-9:,\.]+$/,path);
        }
        phase="assert";
        const out=Reflect.apply(fn,self,args);
        assert.equal(index,count,path);
        assert.deepEqual(Array.from(self),list,path);
        phase="done";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.ok(index<count,path);
        assert.equal(args.length,explicit?2:3,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        if(!explicit) assert.equal(args[2],list[index]+":",path);
        phase="call";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        index++; phase="assert";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"call",path);
        assert.equal(target,ctx.Intl.DateTimeFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],explicit?"en":undefined,path);
        assert.ok(!seen.has(args[1]),path);
        seen.add(args[1]);
        const bag=checkedDateOptions(ctx,path,args[1],{timeZone:list[index]});
        phase="construct";
        try { Reflect.construct(fn,[args[0],bag.proxy],target); }
        catch(error) {
          bag.at(6);
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.equal(error.constructor,ctx.RangeError,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          phase="caught";
          throw error;
        }
        assert.fail("expected RangeError at timeZone read "+path);
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3400}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(errors.size,count,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
