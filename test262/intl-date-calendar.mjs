import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-throws-with-different-calendars.js","dce8dafeadaf86f3a90ef8d4dcf1b123eb1431eda9d8d23c8b0b2da3de3e7023"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-throws-typeerror-with-dissimilar-types.js","1f977bdadfab09150c6736077371b81ddd3c98fab35c5b662b5d282b9ce08460"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-throws-with-different-calendars.js","c571c1312c8263229956d4a79c91ca58442acd2df174075fc94e086bc05f3556"]
]);
export const intlDateCalendarSite=path=>files.has(path);
export function intlDateCalendarMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateCalendar",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const mismatch=path=>path.endsWith("/temporal-objects-throws-typeerror-with-dissimilar-types.js");
export const intlDateCalendarCount=path=>mismatch(path)?1:2;
const text=["1976-11-18T14:23:30+00:00[UTC]","2020-02-20T15:44:56-05:00[America/New_York]"];
const cases=["PlainDateTime","PlainDate"];

export function preflightIntlDateCalendar(ctx,path) {
  assert.ok(files.has(path),path);
  const dtf=new ctx.Intl.DateTimeFormat();
  const {locale,calendar}=dtf.resolvedOptions();
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  assert.equal(typeof ctx.Temporal?.PlainDateTime?.from,"function",path);
  if(mismatch(path)) assert.equal(typeof ctx.Temporal.Instant?.from,"function",path);
  else {
    assert.equal(calendar,"gregory",path);
    for(const family of cases) {
      const probe=ctx.Temporal[family].from("2000-02-29T08:00:00+00:00[UTC]");
      const other=probe.withCalendar("japanese");
      assert.equal(other.calendarId,"japanese",path);
      assert.equal(probe.calendarId,"iso8601",path);
      assert.notEqual(other,probe,path);
    }
  }
  return intlDateCalendarCount(path);
}

export function traceIntlDateCalendar(ctx,script,path) {
  const count=preflightIntlDateCalendar(ctx,path);
  const kind=mismatch(path),method=path.split("/").at(-2),DF=ctx.Intl.DateTimeFormat;
  const ErrorClass=kind?ctx.TypeError:ctx.RangeError;
  const undo=[],seen=new Set(),caught=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let dtf,step=0,active;
  function view(value,family,i,label) {
    assert.equal(Object.getPrototypeOf(value),ctx.Temporal[family].prototype,path);
    if(family==="Instant") {
      assert.equal(i,0,path);
      assert.equal(value.epochNanoseconds,BigInt(ctx.Date.UTC(1976,10,18,14,23,30))*1000000n,path);
    } else {
      assert.equal(value.calendarId,label,path);
      assert.equal(value.toString({calendarName:"never"}),
        text[i].slice(0,family==="PlainDate"?10:19),path);
    }
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(dtf,undefined,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,0,path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      return dtf;
    }});
    for(const name of kind?["Instant","PlainDateTime"]:cases) {
      const family=ctx.Temporal[name];
      hook(family,"from",{apply(fn,self,args) {
        assert.equal(self,family,path);
        assert.equal(active?.stage,"from",path);
        const i=active.values.length;
        assert.equal(name,kind?(i===0?"Instant":"PlainDateTime"):cases[step],path);
        assert.deepEqual(Array.from(args),[text[i]],path);
        const value=Reflect.apply(fn,self,args);
        assert.ok(!seen.has(value),path);
        seen.add(value);
        view(value,name,i,"iso8601");
        active.values.push(value);
        if(i===1) active.stage=kind?"format":"label";
        return value;
      }});
      if(!kind) hook(family.prototype,"withCalendar",{apply(fn,self,args) {
        assert.equal(active?.stage,"label",path);
        assert.equal(name,cases[step],path);
        assert.equal(self,active.values[1],path);
        assert.deepEqual(Array.from(args),["japanese"],path);
        const value=Reflect.apply(fn,self,args);
        assert.ok(!seen.has(value),path);
        seen.add(value);
        view(value,name,1,"japanese");
        view(self,name,1,"iso8601");
        active.values.push(value);
        active.stage="format";
        return value;
      }});
      for(const key of ["valueOf",ctx.Symbol.toPrimitive]) {
        if(Object.hasOwn(family.prototype,key)) hook(family.prototype,key,{apply() {
          assert.fail("unexpected Temporal numeric conversion in "+path);
        }});
      }
    }
    hook(DF.prototype,method,{apply(fn,self,args) {
      assert.equal(active?.stage,"format",path);
      assert.equal(self,dtf,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.values[0],path);
      assert.equal(args[1],active.values[kind?1:2],path);
      try {
        Reflect.apply(fn,self,args);
      } catch(error) {
        assert.equal(error.constructor,ErrorClass,path);
        assert.equal(Object.getPrototypeOf(error),ErrorClass.prototype,path);
        assert.ok(!caught.has(error),path);
        caught.add(error);
        active.stage="caught";
        throw error;
      }
      assert.fail("range call unexpectedly returned in "+path);
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.ok(dtf&&step<count,path);
      assert.equal(active,undefined,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ErrorClass,path);
      assert.equal(typeof args[1],"function",path);
      active={values:[],stage:"from"};
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.equal(active.stage,"caught",path);
      active=undefined;
      step++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.deepEqual([step,caught.size,seen.size],[count,count,count*(kind?2:3)],path);
    return step;
  } finally {
    for(const restore of undo) restore();
  }
}
