import assert from "node:assert/strict";
import { Script } from "node:vm";
import { destination } from "./temporal-move.mjs";
import { validateYear, verifyDate } from "./temporal-merge.mjs";

const shape = /^test\/intl402\/Temporal\/(PlainDate)\/prototype\/(subtract)\/(chinese|dangi)-calendar-dates\.js$/;

export function lunarReverseSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,family,method,calendar] = hit;
  return {family,method,calendar,features:["Temporal"],profile:"temporalLunarReverse"};
}

const units = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const stamp = v => units.map(k=>v[k]);
const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});

// Only the second realm sees the wrappers. The result member is allocated
// by the source but is never used as the expected answer.
export function observeLunarReverse(row,script,ctx) {
  const {path}=row, {family,calendar}=lunarReverseSite(path);
  const C=ctx.Temporal[family], D=ctx.Temporal.Duration;
  const helper=lexical(ctx,"TemporalHelpers");
  const keys=["days","weeks","months","years"];
  const visits=[], seen=new Set(), undo=[];
  let current;
  function wrap(o,k,apply) {
    const slot=Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...slot,value:new Proxy(slot.value,{apply})});
    undo.push(()=>Object.defineProperty(o,k,slot));
  }
  function fresh(o,proto) {
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
    return o;
  }
  function shift(fn,self,args,amount) {
    const date=fresh(Reflect.apply(fn,self,args),C.prototype);
    verifyDate(date,family,calendar,path,true);
    const plan=validateYear(calendar,date.year);
    const epoch=plan.start+plan.widths.slice(0,date.month-1).reduce((x,y)=>x+y,0)+date.day-1;
    assert.equal(epoch,destination(calendar,self,amount,false),path);
    return date;
  }
  try {
    wrap(D,"from",(fn,self,args)=>{
      assert.ok(!current && visits.length<keys.length,path);
      assert.equal(self,D,path);
      assert.equal(args.length,1,path);
      const input=fresh(args[0],ctx.Object.prototype);
      const duration=fresh(Reflect.apply(fn,self,args),D.prototype);
      const fields=units.map(k=>input[k]??0);
      assert.deepEqual(stamp(duration),fields,path);
      current={input,duration,fields};
      return duration;
    });
    wrap(C,"from",(fn,self,args)=>{
      assert.ok(current && !current.start,path);
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      current.bag=fresh(args[0],ctx.Object.prototype);
      current.start=fresh(Reflect.apply(fn,self,args),C.prototype);
      verifyDate(current.start,family,calendar,path,true);
      return current.start;
    });
    wrap(C.prototype,"add",(fn,self,args)=>{
      assert.ok(current?.start && !current.end,path);
      assert.equal(self,current.start,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],current.duration,path);
      current.end=shift(fn,self,args,current.fields);
      current.correct=current.duration.years!==0 && !current.end.monthCode.endsWith("L");
      return current.end;
    });
    wrap(C.prototype,"subtract",(fn,self,args)=>{
      assert.ok(current?.end && !current.extra,path);
      assert.equal(args.length,1,path);
      if (!current.actual) {
        assert.equal(self,current.end,path);
        assert.equal(args[0],current.duration,path);
        current.actual=shift(fn,self,args,current.fields.map(v=>-v));
        return current.actual;
      }
      assert.ok(current.correct,path);
      assert.equal(self,current.start,path);
      fresh(args[0],ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(args[0]),["months"],path);
      assert.equal(args[0].months,1,path);
      current.extra=shift(fn,self,args,[0,-1,0,0]);
      return current.extra;
    });
    wrap(helper,"assertPlainDate",(fn,self,args)=>{
      assert.ok(current?.actual,path);
      assert.equal(self,helper,path);
      assert.equal(!!current.extra,current.correct,path);
      assert.equal(args[0],current.actual,path);
      const exp=current.extra??current.start;
      assert.deepEqual(Array.from(args).slice(1),[exp.year,exp.month,exp.monthCode,exp.day,
        keys[visits.length],exp.era,exp.eraYear],path);
      assert.equal(current.actual.toString(),exp.toString(),path);
      assert.deepEqual(stamp(current.duration),current.fields,path);
      const result=Reflect.apply(fn,self,args);
      visits.push(current);
      current=undefined;
      return result;
    });
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(current,undefined,path);
    assert.equal(visits.length,keys.length,path);
    assert.equal(lexical(ctx,"calendar"),calendar,path);
    const table=lexical(ctx,"durationCases");
    assert.deepEqual(Reflect.ownKeys(table),keys,path);
    for (const [i,x] of visits.entries()) {
      const entry=table[keys[i]];
      assert.equal(x.input,entry.duration,path);
      assert.notEqual(x.bag,entry.startDate,path);
      assert.deepEqual({...x.bag},{...entry.startDate,calendar},path);
    }
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
