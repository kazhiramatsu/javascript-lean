import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRange/date-x-greater-than-y-not-throws.js","521f5939008f6c5132bff2e6babf44a6d573198f5a911edaae7a6e08140b0694"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/date-x-greater-than-y-not-throws.js","3ddc5d67cbee41b25271660cc0e35bc3014b4f3499dac57bf89e3056cb2da982"]
]);
export const intlDateUpdateSite=path=>files.has(path);
export function intlDateUpdateMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateUpdate",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-formatRange"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const order=[[0,1],[0,0],[1,1],[1,0]];
const day=86400000;
function ordinaryTime(value,path) {
  const t=value.getTime();
  assert.ok(Number.isSafeInteger(t)&&Math.abs(t)<=8640000000000000-32*day,path);
  assert.ok(value.getTimezoneOffset()===0,path);
  return t;
}
export function preflightIntlDateUpdate(ctx,path) {
  assert.ok(files.has(path),path);
  const service=new ctx.Intl.DateTimeFormat();
  const {locale,timeZone}=service.resolvedOptions();
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  assert.equal(timeZone,"UTC",path);
  ordinaryTime(new ctx.Date(),path);
  return order.length;
}

export function traceIntlDateUpdate(ctx,script,path) {
  const count=preflightIntlDateUpdate(ctx,path);
  const method=path.split("/").at(-2),parts=method.endsWith("ToParts");
  const DF=ctx.Intl.DateTimeFormat,DP=ctx.Date.prototype;
  const undo=[],dates=[],original=[],conversions=[],arrays=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let dtf,dayOfMonth,after,actual,checked=0;
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(dtf,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      return dtf;
    }});
    hook(ctx,"Date",{construct(fn,args,target) {
      assert.ok(dtf&&dates.length<2,path);
      assert.equal(target,ctx.Date,path);
      assert.equal(args.length,0,path);
      const value=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(value),DP,path);
      assert.ok(!dates.includes(value),path);
      original.push(ordinaryTime(value,path));
      dates.push(value);
      return value;
    }});
    hook(DP,"getDate",{apply(fn,self,args) {
      assert.equal(dates.length,2,path);
      assert.equal(self,dates[1],path);
      assert.equal(dayOfMonth,undefined,path);
      assert.equal(args.length,0,path);
      dayOfMonth=Reflect.apply(fn,self,args);
      assert.equal(dayOfMonth,self.getUTCDate(),path);
      assert.ok(Number.isInteger(dayOfMonth)&&dayOfMonth>=1&&dayOfMonth<=31,path);
      return dayOfMonth;
    }});
    hook(DP,"setDate",{apply(fn,self,args) {
      assert.equal(after,undefined,path);
      assert.ok(dayOfMonth>=1,path);
      assert.equal(self,dates[0],path);
      assert.deepEqual(Array.from(args),[dayOfMonth+1],path);
      const delta=args[0]-self.getUTCDate();
      after=original[0]+delta*day;
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,after,path);
      assert.equal(self.getTime(),after,path);
      assert.equal(dates[1].getTime(),original[1],path);
      return value;
    }});
    for(const key of [ctx.Symbol.toPrimitive,"valueOf"]) hook(DP,key,{apply(fn,self,args) {
      const next=conversions.shift();
      assert.ok(next,path);
      assert.equal(next[0],key,path);
      assert.equal(next[1],self,path);
      assert.deepEqual(Array.from(args),key==="valueOf"?[]:["number"],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,self===dates[0]?after:original[1],path);
      return value;
    }});
    hook(DF.prototype,method,{apply(fn,self,args) {
      assert.ok(Number.isSafeInteger(after)&&checked<count,path);
      assert.equal(actual,undefined,path);
      assert.equal(self,dtf,path);
      assert.equal(args.length,2,path);
      for(let k=0;k<2;k++) {
        const value=dates[order[checked][k]];
        assert.equal(args[k],value,path);
        conversions.push([ctx.Symbol.toPrimitive,value],["valueOf",value]);
      }
      const result=Reflect.apply(fn,self,args);
      assert.equal(conversions.length,0,path);
      actual=typeof result;
      if(parts) {
        assert.ok(Array.isArray(result)&&!arrays.has(result),path);
        assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
        arrays.add(result);
      }
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(actual,parts?"object":"string",path);
      assert.deepEqual(Array.from(args),[actual,actual],path);
      actual=undefined;
      checked++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(checked,count,path);
    assert.equal(actual,undefined,path);
    assert.equal(ctx.x,dates[0],path);
    assert.equal(ctx.y,dates[1],path);
    assert.equal(ctx.dtf,dtf,path);
    assert.equal(dates[0].getTime(),after,path);
    assert.equal(dates[1].getTime(),original[1],path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
