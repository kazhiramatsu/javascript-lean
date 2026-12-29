import assert from "node:assert/strict";
import { Script } from "node:vm";
import { destination } from "./temporal-move.mjs";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const paths = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|ZonedDateTime)\/prototype\/(since|until)\/proleptic-(buddhist|gregory|japanese|roc)\.js$/;
export function distanceProfile(path) {
  if (paths.test(path)) return "temporalDistance";
}

const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});
const dateFields = ["years","months","weeks","days"];
const fields = [...dateFields,"hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const stamp = value => fields.map(k=>value[k]);

function index(calendar,date) {
  const {start,widths}=validateYear(calendar,date.year);
  return start+widths.slice(0,date.month-1).reduce((a,b)=>a+b,0)+(date.day??1)-1;
}

// The first realm executes the original script. In a new realm require
// each duration to reach the helper once and check the inverse calendar
// operation independently, including its month-end clamping point.
export function observeDistance(row,script,original,ctx) {
  const {path}=row;
  const [,family,method,calendar]=paths.exec(path);
  assert.equal(lexical(original,"calendar"),calendar,path);
  const owner=ctx.Temporal[family];
  const helper=lexical(ctx,"TemporalHelpers");
  const dates=new Map(),results=new Map(),bags=new Set();
  const sign=method==="since"?-1:1;
  let pending;
  owner.from=new Proxy(owner.from,{
    apply(fn,self,args) {
      assert.equal(self,owner,path);
      assert.equal(args.length,1,path);
      const [bag]=args;
      assert.equal(bag.calendar,calendar,path);
      const date=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(date),owner.prototype,path);
      assert.ok(!dates.has(date),path);
      verifyDate(date,family,calendar,path);
      for (const k of ["year","monthCode","month","day","hour","minute","timeZone"]) {
        if (Object.hasOwn(bag,k)) assert.equal(date[k==="timeZone"?"timeZoneId":k],bag[k],path);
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
      pending=undefined;
      return Reflect.apply(fn,self,args);
    }
  });
  script.runInContext(ctx,{timeout:3000});
  assert.equal(lexical(ctx,"calendar"),calendar,path);
  assert.equal(pending,undefined,path);
  assert.ok(results.size>0,path);
  assert.equal(bags.size,results.size,path);
  for (const [obj,value] of dates) assert.equal(String(obj),value,path);
  for (const [obj,value] of results) assert.deepEqual(stamp(obj),value,path);
}
