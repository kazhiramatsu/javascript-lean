import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";
import {temporalEraLocal,temporalEraOptions} from "./intl-temporal-era.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-format-with-era.js","529dde29e5b706d120781405cb777dd92e963536f5e8ed03fc037dbe6d7b21e0"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-format-with-era.js","88bd9eb2a1879367b9ff9a3535e3b5690d57b14016e313c8186e3ca7cfcb723d"]
]);

export const intlTemporalEraDifferenceSite=path=>files.has(path);
export function intlTemporalEraDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalEraDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlTemporalEraDifferenceMessage="formatting a PlainDate should work";

// Both unmodified Scripts stop on PlainDate. Subsequent PlainYearMonth,
// PlainDateTime and Instant results are independent capability probes,
// never attributed to the execution of the original source.
export function observeIntlTemporalEraDifference(row,script,fresh) {
  const {path}=row,method=path.split("/").at(-2),pair=method==="formatRange";
  intlTemporalEraDifferenceMetadata(row,"intlTemporalEraDifference");
  const message=intlTemporalEraDifferenceMessage;
  function failure(ctx,origin) {
    assert.throws(()=>script.runInContext(ctx,{timeout:3000}),e=>
      Object.getPrototypeOf(e)===ctx.Test262Error.prototype&&
      e.message===message&&(!origin||origin()===e),path);
  }
  failure(fresh());
  const ctx=fresh(),undo=[],DF=ctx.Intl.DateTimeFormat,argsSeen=[];
  let state="formatter",formatter,caught;
  function step(expected,next) {
    assert.equal(state,expected,path);
    state=next;
  }
  try {
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("formatter","first");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      temporalEraOptions(ctx,args,pair,path);
      formatter=Reflect.construct(fn,args,target);
      temporalEraLocal(formatter,path);
      const o=formatter.resolvedOptions();
      assert.deepEqual([o.era,o.year,o.month,o.day],["narrow","numeric","numeric","numeric"],path);
      return formatter;
    }},path);
    hookNumberUnit(undo,ctx.Temporal,"PlainDate",{construct(fn,args,target) {
      step(argsSeen.length?"second":"first",pair&&!argsSeen.length?"second":"invoke");
      assert.equal(target,ctx.Temporal.PlainDate,path);
      assert.deepEqual(Array.from(args),[2025,11,4+argsSeen.length],path);
      const d=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(d),fn.prototype,path);
      assert.deepEqual([d.calendarId,d.year,d.month,d.day],["iso8601",...args],path);
      assert.ok(!argsSeen.includes(d),path);
      argsSeen.push(d);
      return d;
    }},path);
    watchDateMethod(undo,DF,method,()=>formatter,(fn,self,args)=>{
      step("invoke","startsWith");
      assert.equal(self,formatter,path);
      assert.equal(args.length,pair?2:1,path);
      assert.equal(args.length,argsSeen.length,path);
      for(let i=0;i<args.length;i++) assert.equal(args[i],argsSeen[i],path);
      const answer=Reflect.apply(fn,self,args);
      assert.equal(answer,"A",path);
      const ps=pair?formatter.formatRangeToParts(...args):formatter.formatToParts(...args);
      assert.equal(ps.length,1,path);
      assert.deepEqual({...ps[0]},{type:"era",value:"A",...(pair?{source:"shared"}:{})},path);
      return answer;
    },path);
    hookNumberUnit(undo,ctx.String.prototype,"startsWith",{apply(fn,self,args) {
      step("startsWith","assert");
      assert.equal(self,"A",path);
      assert.deepEqual(Array.from(args),["11"],path);
      const answer=Reflect.apply(fn,self,args);
      assert.equal(answer,false,path);
      return answer;
    }},path);
    hookNumberUnit(undo,ctx,"assert",{apply(fn,self,args) {
      step("assert","checked");
      assert.deepEqual(Array.from(args),[false,message],path);
      try {return Reflect.apply(fn,self,args);}
      catch(e) {caught=e;throw e;}
    }},path);
    failure(ctx,()=>caught);
    assert.equal(state,"checked",path);
    return 1;
  } finally {
    for(const undoOne of undo) undoOne();
  }
}
