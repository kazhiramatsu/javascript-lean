import assert from "node:assert/strict";
import { Script } from "node:vm";
import { destination } from "./temporal-move.mjs";
import { verifyDate, validateYear } from "./temporal-merge.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime|PlainYearMonth)\/prototype\/(until|since)\/(?:era-boundary-(ethiopic|gregory|islamic-civil|islamic-tbla|islamic-umalqura|japanese|roc)|leap-months-(chinese|dangi|hebrew))\.js$/;
const profiles = new Map([
  ["PlainDate","temporalPairDate"], ["PlainDateTime","temporalPairTime"],
  ["PlainYearMonth","temporalPairMonth"], ["ZonedDateTime","temporalPairZoned"],
]);

export const pairProfiles = [...profiles.values()];
export function pairProfile(path) {
  const match=pattern.exec(path);
  return match && profiles.get(match[1]) || undefined;
}

const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const stamp = result => fields.map(k=>result[k]);
const dateLabel = date => [date.year,date.monthCode,date.day].join("-");
const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});
const plain = date => date.toString({calendarName:"never"});

function index(calendar,date) {
  const {start,widths}=validateYear(calendar,date.year);
  return start+widths.slice(0,date.month-1).reduce((a,b)=>a+b,0)+(date.day??1)-1;
}

// ISO and non-ISO receivers carry the same instant or date. At an
// equal UTC clock time there are always 24 hours in a day here.
function expected(delta,week,zoned) {
  const value=Array(10).fill(0);
  if (week) {
    value[2]=Math.trunc(delta/7) || 0;
    value[3]=delta%7 || 0;
  } else if (zoned) value[4]=delta*24 || 0;
  else value[3]=delta || 0;
  return value;
}

// TemporalHelpers.assertDurationsEqual calls assertDuration itself.
// Check both calls and their arguments, including the interpolated
// message. A fresh equal-valued object cannot replace a returned object.
export function observePair(row,script,original,ctx) {
  const {path}=row;
  const [,family,method,era,leap]=pattern.exec(path);
  const calendar=era??leap, ym=family==="PlainYearMonth";
  const zoned=family==="ZonedDateTime", sign=method==="until"?1:-1;
  const owner=ctx.Temporal[family], proto=owner.prototype;
  const helper=lexical(ctx,"TemporalHelpers");
  const dates=new Map(), converted=new Set(), results=new Map();
  const bags=new Set(), events=[];
  let options;
  assert.equal(lexical(original,"calendar"),calendar,path);

  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      assert.equal(args.length,2,path);
      const [bag,reject]=args;
      assert.equal(bag.calendar,calendar,path);
      assert.deepEqual(Reflect.ownKeys(reject),["overflow"],path);
      assert.equal(reject.overflow,"reject",path);
      if (options) assert.equal(options,reject,path);
      options=reject;
      const value=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!dates.has(value),path);
      verifyDate(value,family,calendar,path);
      for (const k of ["year","monthCode","month","day","hour","minute","timeZone"]) {
        if (Object.hasOwn(bag,k)) assert.equal(value[k==="timeZone"?"timeZoneId":k],bag[k],path);
      }
      dates.set(value,String(value));
      return value;
    }
  });
  if (!ym) proto.withCalendar=new Proxy(proto.withCalendar,{
    apply(fn,self,args) {
      assert.ok(dates.has(self),path);
      assert.deepEqual(Array.from(args),["iso8601"],path);
      const iso=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(iso),proto,path);
      assert.equal(iso.calendarId,"iso8601",path);
      assert.equal(plain(iso),plain(self),path);
      if (zoned) assert.equal(iso.epochNanoseconds,self.epochNanoseconds,path);
      assert.ok(!converted.has(iso) && !dates.has(iso),path);
      converted.add(iso);
      events.push({type:"withCalendar",self,iso});
      return iso;
    }
  });
  proto[method]=new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.ok(args.length===1 || args.length===2,path);
      const [other,bag]=args;
      let unit;
      if (args.length===2) {
        assert.ok(!bags.has(bag),path);
        bags.add(bag);
        assert.deepEqual(Reflect.ownKeys(bag),["largestUnit"],path);
        const opt=Object.getOwnPropertyDescriptor(bag,"largestUnit");
        assert.ok(opt.enumerable && opt.writable && opt.configurable,path);
        unit=opt.value;
        assert.ok(["years","months","weeks"].includes(unit),path);
      }
      const result=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),ctx.Temporal.Duration.prototype,path);
      assert.ok(!results.has(result),path);
      const values=stamp(result);
      assert.ok(values.every(Number.isSafeInteger),path);
      results.set(result,values);
      events.push({type:method,self,other,unit,result});
      return result;
    }
  });
  for (const type of ym?["assertDuration"]:["assertDuration","assertDurationsEqual"]) {
    helper[type]=new Proxy(helper[type],{
      apply(fn,self,args) {
        assert.equal(self,helper,path);
        events.push({type,args:Array.from(args)});
        return Reflect.apply(fn,self,args);
      }
    });
  }

  script.runInContext(ctx,{timeout:5000});
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  assert.equal(lexical(ctx,"options"),options,path);
  const rows=lexical(ctx,"tests"), arrays=new Set();
  function array(xs,n) {
    assert.ok(Array.isArray(xs) && !arrays.has(xs),path);
    assert.equal(xs.length,n,path);
    arrays.add(xs);
  }
  assert.ok(rows.length>0,path);
  array(rows,rows.length);
  let at=0;
  function next(type) {
    const event=events[at++];
    assert.equal(event?.type,type,path);
    return event;
  }
  function use(self,other,unit) {
    const event=next(method);
    assert.equal(event.self,self,path);
    assert.equal(event.other,other,path);
    assert.equal(event.unit,unit,path);
    return event.result;
  }
  function duration(result,values,description) {
    const {args}=next("assertDuration");
    assert.equal(args[0],result,path);
    assert.deepEqual(args.slice(1),[...values,description],path);
    assert.deepEqual(results.get(result),values,path);
  }
  function iso(date) {
    const event=next("withCalendar");
    assert.equal(event.self,date,path);
    return event.iso;
  }
  for (const entry of rows) {
    array(entry,4);
    const [one,two,years,months]=entry;
    assert.ok(dates.has(one) && dates.has(two),path);
    const target=index(calendar,two);
    for (const [unit,tuple] of [["years",years],["months",months]]) {
      array(tuple,ym?3:5);
      const text=tuple.at(-1);
      assert.equal(typeof text,"string",path);
      const values=Array.from(tuple).slice(0,-1).concat(Array(ym?8:6).fill(0));
      if (unit==="months") assert.equal(values[0],0,path);
      assert.equal(values[2],0,path);
      duration(use(one,two,unit),values,text);
      const change=values.slice(0,4).map(v=>v*sign);
      assert.equal(destination(calendar,one,change,false),target,path);
    }
    if (ym) continue;
    const a=iso(one), b=iso(two), days=sign*(target-index(calendar,one));
    for (const unit of ["weeks",undefined]) {
      const direct=use(one,two,unit), other=use(a,b,unit);
      const {args}=next("assertDurationsEqual");
      assert.equal(args.length,3,path);
      assert.equal(args[0],direct,path);
      assert.equal(args[1],other,path);
      const text=dateLabel(one)+" : "+dateLabel(two)+" largestUnit "+(unit??"days");
      assert.equal(args[2],text,path);
      const values=expected(days,unit==="weeks",zoned);
      assert.deepEqual(results.get(other),values,path);
      duration(direct,values,text);
    }
  }
  assert.equal(at,events.length,path);
  for (const [date,before] of dates) assert.equal(String(date),before,path);
  for (const [result,values] of results) assert.deepEqual(stamp(result),values,path);
}
