import assert from "node:assert/strict";
import { Script } from "node:vm";
import { intervalProfile, observeInterval } from "./temporal-interval.mjs";
import { pairProfiles, pairProfile, observePair } from "./temporal-pair.mjs";
import { destination } from "./temporal-move.mjs";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const paths = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(since|until)\/proleptic-(buddhist|gregory|japanese|roc)\.js$/;
const matrices = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/(basic|intercalary-month|leap-year)-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
const monthEnds = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(since|until)\/wrapping-at-end-of-month-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
const families = new Map([
  ["PlainDate","temporalMatrixDate"],["PlainDateTime","temporalMatrixTime"],
  ["ZonedDateTime","temporalMatrixZoned"],["PlainYearMonth","temporalMatrixMonth"],
]);
export const distanceProfiles = new Set(["temporalInterval","temporalDistance","temporalWrap",...pairProfiles,...families.values()]);
export function distanceProfile(path) {
  if (intervalProfile(path)) return "temporalInterval";
  if (paths.test(path)) return "temporalDistance";
  if (monthEnds.test(path)) return "temporalWrap";
  const pair=pairProfile(path);
  if (pair) return pair;
  const match=matrices.exec(path);
  if (!match) return;
  const [,family,,group,calendar]=match;
  if (group==="intercalary-month" && !["coptic","ethioaa","ethiopic"].includes(calendar)) return;
  if (group==="leap-year" && (family==="PlainYearMonth" ||
      !["buddhist","gregory","japanese","persian","roc"].includes(calendar))) return;
  return families.get(family);
}

const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});
const dateFields = ["years","months","weeks","days"];
const fields = [...dateFields,"hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const stamp = value => fields.map(k=>value[k]);

function index(calendar,date) {
  const {start,widths}=validateYear(calendar,date.year);
  return start+widths.slice(0,date.month-1).reduce((a,b)=>a+b,0)+(date.day??1)-1;
}

// In each month-end loop, the end date is bound before the loop.
// The receiver is created anew inside the loop for each largest unit.
function checkMonthEnds(traces,path) {
  const groups=new Map();
  for (const trace of traces) {
    const {two,unit,message}=trace;
    const label=/ \((years|months)\)$/.exec(message);
    if (!label) continue;
    assert.equal(label[1],unit,path);
    let group=groups.get(two);
    if (!group) groups.set(two,group=[]);
    group.push({...trace,title:message.slice(0,label.index)});
  }
  assert.ok(groups.size>0,path);
  for (const group of groups.values()) {
    const n=group.length/2;
    assert.ok(Number.isInteger(n),path);
    for (let i=0;i<n;i++) {
      const year=group[i],month=group[n+i];
      assert.equal(year.unit,"years",path);
      assert.equal(month.unit,"months",path);
      assert.equal(year.title,month.title,path);
      assert.notEqual(year.one,month.one,path);
      assert.equal(String(year.one),String(month.one),path);
      assert.deepEqual(year.values,month.values,path);
    }
  }
}

// The first realm executes the original script. In a new realm require
// each duration to reach the helper once and check the inverse calendar
// operation independently, including its month-end clamping point.
export function observeDistance(row,script,original,ctx) {
  const {path}=row;
  assert.ok(distanceProfile(path),path);
  if (intervalProfile(path)) return observeInterval(row,script,original,ctx);
  if (pairProfile(path)) return observePair(row,script,original,ctx);
  const matrix=matrices.exec(path),wrap=monthEnds.exec(path);
  const [,family,method]=matrix??wrap??paths.exec(path);
  const calendar=matrix?matrix[4]:(wrap??paths.exec(path))[3];
  const traces=[];
  let reject;
  assert.equal(lexical(original,"calendar"),calendar,path);
  const owner=ctx.Temporal[family];
  const helper=lexical(ctx,"TemporalHelpers");
  const dates=new Map(),results=new Map(),bags=new Set();
  const sign=method==="since"?-1:1;
  let pending;
  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      if (args.length===2) {
        assert.ok(matrix||wrap,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["overflow"],path);
        assert.equal(args[1].overflow,"reject",path);
        if (reject) assert.equal(args[1],reject,path);
        reject=args[1];
      } else assert.equal(args.length,1,path);
      const [bag]=args;
      assert.equal(bag.calendar,calendar,path);
      const date=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(date),owner.prototype,path);
      assert.ok(!dates.has(date),path);
      verifyDate(date,family,calendar,path);
      for (const k of ["year","monthCode","month","day","hour","minute","timeZone"]) {
        if (!Object.hasOwn(bag,k)) continue;
        // Only the default overflow policy can clamp an overlong day.
        let expected=bag[k];
        if (k==="day" && args.length===1) {
          const {widths}=validateYear(calendar,bag.year);
          assert.ok(Number.isSafeInteger(expected) && expected>0,path);
          expected=Math.min(expected,widths[date.month-1]);
        }
        assert.equal(date[k==="timeZone"?"timeZoneId":k],expected,path);
      }
      dates.set(date,String(date));
      return date;
    }
  });
  owner.prototype[method]=new Proxy(owner.prototype[method],{
    apply(fn,self,args) {
      assert.equal(pending,undefined,path);
      assert.equal(args.length,2,path);
      const [other,options]=args;
      assert.ok(dates.has(self) && dates.has(other),path);
      assert.ok(!bags.has(options),path);
      bags.add(options);
      assert.deepEqual(Reflect.ownKeys(options),["largestUnit"],path);
      const opt=Object.getOwnPropertyDescriptor(options,"largestUnit");
      assert.ok(opt.enumerable && opt.writable && opt.configurable,path);
      const unit=dateFields.indexOf(opt.value);
      assert.ok(unit>=0,path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),ctx.Temporal.Duration.prototype,path);
      assert.ok(!results.has(out),path);
      const values=stamp(out);
      assert.ok(values.every(Number.isSafeInteger),path);
      assert.ok(values.slice(0,unit).every(n=>Object.is(n,0)),path);
      assert.ok(values.slice(4).every(n=>Object.is(n,0)),path);
      if (unit!==2) assert.equal(out.weeks,0,path);
      if (unit===2) assert.ok(Math.abs(out.days)<7,path);
      const oriented=values.slice(0,4).map(n=>sign*n);
      assert.equal(destination(calendar,self,oriented,false),index(calendar,other),path);
      results.set(out,values);
      if (matrix||wrap) traces.push({one:self,two:other,unit:opt.value,values});
      pending=out;
      return out;
    }
  });
  helper.assertDuration=new Proxy(helper.assertDuration,{
    apply(fn,self,args) {
      assert.equal(self,helper,path);
      assert.equal(args.length,12,path);
      assert.ok(pending && args[0]===pending,path);
      assert.deepEqual(Array.from(args).slice(1,11),results.get(pending),path);
      assert.equal(typeof args[11],"string",path);
      if (matrix||wrap) traces.at(-1).message=args[11];
      pending=undefined;
      return Reflect.apply(fn,self,args);
    }
  });
  script.runInContext(ctx,{timeout:3000});
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  assert.equal(pending,undefined,path);
  assert.ok(results.size>0,path);
  assert.equal(bags.size,results.size,path);
  if (reject) assert.equal(lexical(ctx,"options"),reject,path);
  if (wrap) checkMonthEnds(traces,path);
  if (matrix) {
    const table=lexical(ctx,"tests"), arrays=new Set();
    const mark=xs=>{
      assert.ok(Array.isArray(xs) && !arrays.has(xs),path);
      arrays.add(xs);
    };
    mark(table);
    let k=0;
    for (const row of table) {
      mark(row);
      const [a,b,description,...units]=row;
      assert.ok(dates.has(a) && dates.has(b),path);
      assert.equal(typeof description,"string",path);
      for (const entry of units) {
        mark(entry);
        assert.equal(entry.length,family==="PlainYearMonth"?3:5,path);
        const trace=traces[k++];
        assert.ok(trace,path);
        assert.equal(trace.one,a,path);
        assert.equal(trace.two,b,path);
        const [unit,...numbers]=entry;
        assert.equal(trace.unit,unit,path);
        const expected=numbers.concat(Array(10-numbers.length).fill(0));
        assert.deepEqual(trace.values,expected,path);
        const message=trace.message;
        assert.ok(message===description || message===description+" (largestUnit = "+unit+")" ||
          message===description+" (largest unit "+unit+")",path);
      }
    }
    assert.equal(traces.length,k,path);
  }
  for (const [obj,value] of dates) assert.equal(String(obj),value,path);
  for (const [obj,value] of results) assert.deepEqual(stamp(obj),value,path);
}
