import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDateMethod} from "./intl-date-edge.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-no-time-clip.js","e508bf0fb692a8d7230b8a16a69deb28cd57cb0864819653d76f79ad01e2de05"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-no-time-clip.js","d70a52f7376ef3bee2e88c5023149e6781d6b3c9df533fd4202775bd5387b72e"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-no-time-clip.js","e6fd51c6fd5ea3e2c67169480525f6634f13d1b5d8a14d3fa390cf1872c52e1a"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-no-time-clip.js","0ed099e670fed599096ccd92eaa933b1d86f55f3e6caa9bf94fb05a79c64f43f"]
]);
export const intlTemporalLimitDifferenceSite=path=>files.has(path);
export function intlTemporalLimitDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalLimitDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlTemporalLimitDifferenceMessage=
  "Temporal error: Instant nanoseconds are not within a valid epoch range.";

const low=[-271821,4,19],high=[275760,9,13];

// Independent controls use in-range years. Verify the unobserved
// locale conventions on the same month/day and calendar choices.
// No result of a control is counted as an assertion in the Script.
function controls(ctx,path) {
  for(const calendar of ["iso8601","gregory"]) {
    const fmt=new ctx.Intl.DateTimeFormat("en",{calendar});
    const o=fmt.resolvedOptions();
    assert.deepEqual([o.locale,o.calendar,o.numberingSystem],["en",calendar,"latn"],path);
    for(const kind of ["PlainDate","PlainDateTime","PlainYearMonth"]) {
      const args=[low,high].map(([,m,d],i)=>{
        const a=[2000+i,m];
        if(kind!=="PlainYearMonth") a.push(d);
        if(kind==="PlainDateTime") a.push(...(i?[23,59,59,999,999,999]:[0,0,0,0,0,1]));
        return new ctx.Temporal[kind](...a,calendar);
      });
      function visible(ps) {
        return Array.from(ps).filter(p=>["year","month","day"].includes(p.type))
          .map(p=>[p.type,p.value,p.source]);
      }
      function expected(i,source) {
        const year=["year",String(2000+i),source],iso=calendar==="iso8601",
          month=["month",(iso?"0":"")+(i?"9":"4"),source],
          day=["day",i?"13":"19",source],set=iso?[year,month,day]:[month,day,year];
        return kind==="PlainYearMonth"?set.filter(p=>p!==day):set;
      }
      for(const [i,v] of args.entries())
        assert.deepEqual(visible(fmt.formatToParts(v)),expected(i,undefined),path+" "+calendar+" "+kind);
      assert.deepEqual(visible(fmt.formatRangeToParts(...args)),
        [...expected(0,"startRange"),...expected(1,"endRange")],path+" "+calendar+" "+kind);
    }
  }
}

// Shared by the separately pinned weekday and Arabic-Indic observers.
// The Arabic run alone has an earlier normal result and two assertions.
export function observeTemporalLowerBound(row,script,fresh,fixture) {
  const {path}=row,method=path.split("/").at(-2),pair=method.startsWith("formatRange");
  const {locale,options,numberingSystem,marked,preflight,earlier}=fixture;
  const expected=earlier?[high,low]:pair?[low,high]:[low];
  function failure(ctx,origin) {
    assert.throws(()=>script.runInContext(ctx,{timeout:3000}),e=>
      Object.getPrototypeOf(e)===ctx.RangeError.prototype&&e.name==="RangeError"&&
      e.message===intlTemporalLimitDifferenceMessage&&(!origin||origin()===e),path);
  }
  failure(fresh());
  const ctx=fresh(),undo=[],DF=ctx.Intl.DateTimeFormat,argsSeen=[];
  preflight(ctx,path);
  let formatter,caught,index=0,checks=0,state="formatter";
  function step(expected,next) {
    assert.equal(state,expected,path);
    state=next;
  }
  try {
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("formatter","input");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],locale,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),Reflect.ownKeys(options),path);
      assert.deepEqual({...args[1]},options,path);
      formatter=Reflect.construct(fn,args,target);
      const o=formatter.resolvedOptions();
      assert.deepEqual([o.locale,o.calendar,o.numberingSystem],[locale,"iso8601",numberingSystem],path);
      return formatter;
    }},path);
    hookNumberUnit(undo,ctx.Temporal,"PlainDate",{construct(fn,args,target) {
      step("input",pair&&!argsSeen.length?"input":"invoke");
      assert.equal(target,ctx.Temporal.PlainDate,path);
      assert.ok(argsSeen.length<expected.length,path);
      const values=expected[argsSeen.length];
      assert.deepEqual(Array.from(args),marked?[...values,"iso8601"]:values,path);
      const v=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(v),fn.prototype,path);
      assert.deepEqual([v.year,v.month,v.day,v.calendarId],[...values,"iso8601"],path);
      assert.ok(!argsSeen.includes(v),path);
      argsSeen.push(v);
      return v;
    }},path);
    for(const key of ["PlainYearMonth","PlainDateTime"]) {
      hookNumberUnit(undo,ctx.Temporal,key,{construct(){assert.fail(path+" reached "+key);}},path);
    }
    watchDateMethod(undo,DF,method,()=>formatter,(fn,self,args)=>{
      const normal=earlier&&index===0;
      step("invoke",normal?"includes":"failing");
      assert.equal(self,formatter,path);
      assert.equal(args.length,pair?2:1,path);
      for(let i=0;i<args.length;i++) assert.equal(args[i],argsSeen[index+i],path);
      index+=args.length;
      if(normal) {
        const text=Reflect.apply(fn,self,args);
        assert.equal(text,earlier.text,path);
        return text;
      }
      assert.equal(index,expected.length,path);
      try {return Reflect.apply(fn,self,args);}
      catch(e) {step("failing","failed");caught=e;throw e;}
    },path);
    hookNumberUnit(undo,ctx.String.prototype,"includes",{apply(fn,self,args) {
      step("includes","assert");
      assert.equal(self,earlier.text,path);
      assert.deepEqual(Array.from(args),[earlier.assertions[checks][0]],path);
      const found=Reflect.apply(fn,self,args);
      assert.equal(found,true,path);
      return found;
    }},path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(){assert.fail(path+" reached assert.sameValue");}},path);
    hookNumberUnit(undo,ctx,"assert",{apply(fn,self,args) {
      step("assert",checks+1===earlier?.assertions.length?"input":"includes");
      assert.deepEqual(Array.from(args),[true,earlier.assertions[checks][1]+earlier.text],path);
      const result=Reflect.apply(fn,self,args);
      checks++;
      return result;
    }},path);
    failure(ctx,()=>caught);
    assert.equal(state,"failed",path);
    assert.equal(argsSeen.length,expected.length,path);
    assert.equal(checks,earlier?.assertions.length??0,path);
    return 1;
  } finally {
    for(const undoOne of undo) undoOne();
  }
}

export function observeIntlTemporalLimitDifference(row,script,fresh) {
  intlTemporalLimitDifferenceMetadata(row,"intlTemporalLimitDifference");
  return observeTemporalLowerBound(row,script,fresh,{locale:"en",options:{calendar:"iso8601"},
    numberingSystem:"latn",marked:true,preflight:controls});
}
