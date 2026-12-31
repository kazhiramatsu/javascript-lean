import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-format-weekday-long.js","bf0f5461163aed1a34f2055927c0967eb4aff687f1bdd3359a36a1c063f6bfce"]
]);

export const intlTemporalLongDaySite=path=>files.has(path);
export function intlTemporalLongDayMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalLongDay",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// The weekday-only guard must succeed. Watch HasProperty on the
// resolved record, without interposing on unrelated Array operations.
export function observeIntlTemporalLongDay(row,script,ctx) {
  const {path}=row;
  intlTemporalLongDayMetadata(row,"intlTemporalLongDay");
  const DF=ctx.Intl.DateTimeFormat,D=ctx.Date;
  const keys=["era","year","month","day","hour","minute","second","timeZoneName"];
  const source="1976-11-18T15:23:30",iso="1976-11-18T14:23:30Z";
  const calls=[["Date",source],["PlainDateTime",source],["PlainDate",source],["Instant",iso]];
  const undo=[],made=new Set();
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  assert.equal(new DF().resolvedOptions().timeZone,"UTC",path);
  let phase="formatter",instance,n=0,input,name,baseline,visits=0;
  function step(x,y) {
    assert.equal(phase,x,path);
    phase=y;
  }
  function check(f,args) {
    step("input","call");
    assert.equal(calls[n][0],f,path);
    assert.deepEqual(Array.from(args),[calls[n][1]],path);
  }
  function remember(x) {
    assert.ok(!made.has(x),path);
    made.add(x);
    input=x;
    step("call","format");
    return x;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("formatter","options");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual({...args[1]},{weekday:"long",timeZone:"+00:00"},path);
      instance=Reflect.construct(fn,args,target);
      return instance;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      step("options","guard");
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      const r=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
      assert.deepEqual({...r},{locale:"en-US",calendar:"gregory",numberingSystem:"latn",
        timeZone:"+00:00",weekday:"long"},path);
      return new Proxy(r,{has(t,key) {
        step("guard","lookup");
        assert.equal(key,keys[visits++],path);
        const found=Reflect.has(t,key);
        assert.equal(found,false,path);
        step("lookup",visits===keys.length?"input":"guard");
        return found;
      }});
    }});
    hook(ctx,"Date",{construct(fn,args,target) {
      check("Date",args);
      assert.equal(target,ctx.Date,path);
      const d=Reflect.construct(fn,args,target);
      assert.equal(d.getTime(),D.UTC(1976,10,18,15,23,30),path);
      assert.equal(d.getUTCDay(),4,path);
      assert.ok(d.getTimezoneOffset()===0,path);
      return remember(d);
    }});
    for(const [f] of calls.slice(1)) hook(ctx.Temporal[f],"from",{apply(fn,self,args) {
      check(f,args);
      assert.equal(self,ctx.Temporal[f],path);
      const x=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(x),self.prototype,path);
      if(f==="Instant") assert.equal(x.epochMilliseconds,D.UTC(1976,10,18,14,23,30),path);
      else {
        assert.deepEqual([x.calendarId,x.year,x.month,x.day,x.dayOfWeek],["iso8601",1976,11,18,4],path);
        if(f==="PlainDateTime") assert.deepEqual([x.hour,x.minute,x.second],[15,23,30],path);
      }
      return remember(x);
    }});
    watchDateMethod(undo,DF,"format",()=>instance,(fn,self,args)=>{
      step("format","read");
      assert.equal(self,instance,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],input,path);
      name=Reflect.apply(fn,self,args);
      assert.equal(name,"Thursday",path);
      if(n===0) {
        baseline=name;
        n++;
        step("read","input");
      } else step("read","assert");
      return name;
    },path);
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      step("assert","probe");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[name,baseline],path);
      const result=Reflect.apply(fn,self,args);
      step("probe",++n===calls.length?"done":"input");
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.deepEqual([phase,n,visits,made.size],["done",4,8,4],path);
    return n-1;
  } finally {
    for(const f of undo) f();
  }
}
