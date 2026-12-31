import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatToParts/compare-to-temporal.js","3489c3e391a369c778724256779a7306b7ab14cf8b49a1752d0453faf4246b95"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/compare-to-temporal-lunisolar.js","a2aaeb68a67e1f4e95c81a7eec113474f4ee4e730b804e8df09a1387d446489e"]
]);
const [ordinary,split]=files.keys();
export const intlLunarCompareSite=path=>path===ordinary;
export const intlLunarCompareDifferenceSite=path=>path===split;

export function intlLunarCompareMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,path===split?"intlLunarCompareDifference":"intlLunarCompare",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal","Intl.Era-monthcode"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const plain=["buddhist","coptic","ethioaa","ethiopic","gregory","indian","islamic-civil",
  "islamic-tbla","islamic-umalqura","japanese","persian","roc"];
const leapYears=new Set([2031,2033,2036,2039,2042,2044,2047]);
const lastDay="2030-03-03[u-ca=chinese]";
export const intlLunarCompareMessage="date = "+lastDay+", day Expected SameValue(«30», «29») to be true";
function failure(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:30000}),e=>
    Object.getPrototypeOf(e)===ctx.Test262Error.prototype&&e.message===intlLunarCompareMessage&&
    (!origin||origin()===e),path);
}

function trace(row,script,ctx,lunar) {
  const {path}=row;
  const undo=[];
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  const P=ctx.Temporal.PlainDate, dp=P.prototype, fp=ctx.Intl.DateTimeFormat.prototype;
  const roster=lunar?["chinese"]:plain;
  let phase="formatter",index=0,isoYear=2050,ordinal=1,max,leaps=0,df,seed,date,iso,ms;
  let calls=0,formats=0,checks=0,active,bad,error;
  let expected=[],lookup=0;
  function move(from,to) {
    assert.equal(phase,from,path);
    phase=to;
  }
  function numeric(text) {
    assert.match(text,/^[0-9]{1,4}$/,path);
    return +text;
  }
  function record(parts) {
    const year=Array.prototype.find.call(parts,x=>x.type==="year"||(lunar&&x.type==="relatedYear")).value;
    const day=Array.prototype.find.call(parts,x=>x.type==="day").value;
    const month=Array.prototype.find.call(parts,x=>x.type==="month").value;
    const label=String(date), y=numeric(year), d=numeric(day);
    const marked=lunar&&month.endsWith("bis");
    const monthIndex=numeric(marked?month.slice(0,-3):month);
    const m=lunar?"M"+String(monthIndex).padStart(2,"0")+(marked?"L":""):monthIndex;
    const wantY=lunar?date.year:(date.eraYear??date.year),wantM=lunar?date.monthCode:date.month;
    assert.equal(y,wantY,path);
    assert.equal(m,wantM,path);
    bad=lunar&&isoYear===2031;
    if (bad) {
      assert.equal(ordinal,1,path);
      assert.equal(label,lastDay,path);
      assert.equal(ms,21976*86400000,path);
      assert.equal(date.day,29,path);
      assert.deepEqual(Array.from(parts,p=>[p.type,p.value]),
        [["month","1"],["literal","/"],["day","30"],["literal","/"],["relatedYear","2030"]],path);
    } else assert.equal(d,date.day,path);
    if (marked) {
      leaps++;
      expected.push(["assert",true,"Formatter should return month with numeric part for "+label+": "+month]);
    }
    const integral=(key,value)=>expected.push(["assert",true,
      "Formatter should return numeric "+key+" for "+label+": "+value]);
    integral("year",year);
    if (!lunar) integral("month",month);
    integral("day",day);
    const start="date = "+label+", ";
    expected.push(["sameValue",y,wantY,start+"year"],
      ["sameValue",m,wantM,start+(lunar?"monthCode":"month")],
      ["sameValue",d,date.day,start+"day"]);
  }
  function observe(name,fn,self,args) {
    assert.equal(phase,"assertions",path);
    const check=expected.shift();
    assert.ok(check,path);
    assert.equal(name,check[0],path);
    assert.equal(args.length+1,check.length,path);
    for (let i=0;i<args.length;i++) assert.equal(args[i],check[i+1],path);
    if (bad&&expected.length===0) {
      assert.equal(checks,1186,path);
      move("assertions","failed");
      try { return Reflect.apply(fn,self,args); }
      catch (e) { error=e;throw e; }
    }
    const result=Reflect.apply(fn,self,args);
    checks++;
    if (!expected.length) {
      if (++ordinal<=max) move("assertions","from");
      else if (--isoYear>=1950) move("assertions","seed");
      else if (++index<roster.length) {
        isoYear=2050;
        move("assertions","formatter");
      } else move("assertions","done");
    }
    return result;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      move("formatter","seed");
      const calendar=roster[index];
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      const opts=checkedDateOptions(ctx,path,args[1],{calendar,timeZone:"UTC",
        year:"numeric",month:"numeric",day:"numeric"});
      df=Reflect.construct(fn,["en",opts.proxy],target);
      opts.at(dateOptionKeys.length);
      const ro=df.resolvedOptions();
      assert.deepEqual([ro.calendar,ro.timeZone,ro.numberingSystem],[calendar,"UTC","latn"],path);
      return df;
    }});
    hook(ctx.Temporal,"PlainDate",{construct(fn,args,target) {
      move("seed","from");
      assert.deepEqual(Array.from(args),[isoYear,1,1,roster[index]],path);
      seed=Reflect.construct(fn,args,target);
      ordinal=1;
      max=lunar?seed.monthsInYear:12;
      if (lunar) {
        assert.equal(seed.year,isoYear-1,path);
        assert.equal(max,leapYears.has(seed.year)?13:12,path);
      } else assert.ok(seed.monthsInYear>=12,path);
      calls++;
      return seed;
    }});
    hook(P,"from",{apply(fn,self,args) {
      move("from","iso");
      assert.equal(self,ctx.Temporal.PlainDate,path);
      assert.equal(args.length,1,path);
      const calendar=roster[index],year=seed.year,day=lunar?30:31;
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.deepEqual({...args[0]},{calendar,year,month:ordinal,day},path);
      date=Reflect.apply(fn,self,args);
      assert.equal(date.year,year,path);
      assert.equal(date.calendarId,calendar,path);
      assert.equal(date.month,ordinal,path);
      assert.equal(date.day,Math.min(day,date.daysInMonth),path);
      return date;
    }});
    hook(dp,"withCalendar",{apply(fn,self,args) {
      move("iso","zone");
      assert.equal(self,date,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],"iso8601",path);
      iso=Reflect.apply(fn,self,args);
      assert.equal(iso.calendarId,"iso8601",path);
      return iso;
    }});
    hook(dp,"toZonedDateTime",{apply(fn,self,args) {
      move("zone","format");
      assert.equal(self,iso,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],"UTC",path);
      const z=Reflect.apply(fn,self,args);
      ms=Date.UTC(iso.year,iso.month-1,iso.day);
      assert.equal(z.epochMilliseconds,ms,path);
      return z;
    }});
    hook(fp,"formatToParts",{apply(fn,self,args) {
      move("format","find");
      assert.equal(self,df,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ms,path);
      active=Reflect.apply(fn,self,args);
      lookup=0;
      record(active);
      formats++;
      return active;
    }});
    hook(ctx.Array.prototype,"find",{apply(fn,self,args) {
      if (self!==active) return Reflect.apply(fn,self,args);
      assert.equal(phase,"find",path);
      assert.equal(args.length,1,path);
      const key=["year","month","day"][lookup];
      let pos=0;
      const result=Reflect.apply(fn,self,[new Proxy(args[0],{apply(f,that,a) {
        assert.equal(a[0],self[pos],path);
        assert.equal(a[1],pos++,path);
        assert.equal(a[2],self,path);
        const matched=Reflect.apply(f,that,a);
        assert.equal(matched,a[0].type===key||(lunar&&key==="year"&&a[0].type==="relatedYear"),path);
        return matched;
      }})]);
      assert.ok(result&&result===self[pos-1],path);
      if (++lookup===3) move("find","assertions");
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args){return observe("sameValue",fn,self,args);}});
    hook(ctx,"assert",{apply(fn,self,args){return observe("assert",fn,self,args);}});
    if (lunar) {
      failure(ctx,script,path,()=>error);
      assert.deepEqual([phase,calls,formats,leaps,checks,expected.length],["failed",20,236,7,1186,0],path);
      return 1;
    }
    assert.equal(script.runInContext(ctx,{timeout:30000}),undefined,path);
    assert.deepEqual([phase,calls,formats,leaps,checks,expected.length],["done",1212,14544,0,87264,0],path);
    return checks;
  }finally{for(const restore of undo) restore();}
}

export function observeIntlLunarCompare(row,script,ctx) {
  intlLunarCompareMetadata(row,"intlLunarCompare");
  return trace(row,script,ctx,false);
}

export function observeIntlLunarCompareDifference(row,script,fresh) {
  intlLunarCompareMetadata(row,"intlLunarCompareDifference");
  const a=fresh();
  failure(a,script,row.path);
  const b=fresh();
  assert.notEqual(a,b,row.path);
  return trace(row,script,b,true);
}
