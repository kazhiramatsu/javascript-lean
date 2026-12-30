import assert from "node:assert/strict";
import { Script } from "node:vm";
import { verifyDate } from "./temporal-merge.mjs";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/with\/(chinese|dangi)-calendar-dates\.js$/;

export function lunarUpdateSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,family,calendar] = hit;
  return {family,calendar,features:["Temporal"],profile:"temporalLunarUpdate"};
}

const lexical = (ctx,name) => new Script(name).runInContext(ctx,{timeout:1000});

// This is a second execution in a fresh realm. Observe the actual receiver,
// argument and helper identities before checking the table after the loop.
export function observeLunarUpdate(row,script,ctx) {
  const {path} = row, {family,calendar} = lunarUpdateSite(path);
  const ym = family === "PlainYearMonth", zoned = family === "ZonedDateTime";
  const familyOut = zoned ? "PlainDateTime" : family;
  const C = ctx.Temporal[family], helper = lexical(ctx,"TemporalHelpers");
  const updates = ym ? ["month","year"] : ["day","month","year"];
  const keys = ["year2000","year1900",calendar === "chinese" ? "year2100" : "year2050"];
  const seen = new Set(), visits = [], undo = [];
  let trace;
  function wrap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
    undo.push(()=>Object.defineProperty(o,k,d));
  }
  function fresh(o,proto) {
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
    return o;
  }
  function stamp(v) {
    return [v.year,v.month,v.monthCode,...(ym?[]:[v.day])];
  }
  function instance(fn,self,args) {
    const result = fresh(Reflect.apply(fn,self,args),C.prototype);
    verifyDate(result,family,calendar,path,true);
    return result;
  }
  try {
    wrap(C,"from",(fn,self,args)=>{
      assert.ok(!trace && visits.length < keys.length,path);
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      const bag = fresh(args[0],ctx.Object.prototype);
      assert.equal(bag.calendar,calendar,path);
      assert.equal(bag.timeZone,zoned?"UTC":undefined,path);
      const first = instance(fn,self,args);
      assert.deepEqual(stamp(first),[bag.year,bag.month,bag.monthCode??first.monthCode,...(ym?[]:[bag.day])],path);
      trace = {bag,first,original:stamp(first),current:first,step:0,results:[]};
      return first;
    });
    wrap(C.prototype,"with",(fn,self,args)=>{
      assert.ok(trace && !trace.next,path);
      assert.equal(self,trace.current,path);
      assert.equal(args.length,1,path);
      const key = updates[trace.step];
      fresh(args[0],ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(args[0]),[key],path);
      assert.equal(args[0][key],key==="year"?2025:1,path);
      const old = stamp(self);
      trace.next = instance(fn,self,args);
      assert.deepEqual(stamp(self),old,path);
      assert.deepEqual(stamp(trace.first),trace.original,path);
      return trace.next;
    });
    if (zoned) wrap(C.prototype,"toPlainDateTime",(fn,self,args)=>{
      assert.ok(trace?.next && !trace.plain,path);
      assert.equal(self,trace.next,path);
      assert.equal(args.length,0,path);
      trace.plain = fresh(Reflect.apply(fn,self,args),ctx.Temporal.PlainDateTime.prototype);
      verifyDate(trace.plain,familyOut,calendar,path,true);
      assert.deepEqual(stamp(trace.plain),stamp(self),path);
      return trace.plain;
    });
    wrap(helper,"assert"+familyOut,(fn,self,args)=>{
      assert.ok(trace?.next,path);
      assert.equal(self,helper,path);
      assert.equal(args[0],zoned?trace.plain:trace.next,path);
      const part = updates[trace.step], name = keys[visits.length];
      const fields = [part==="year"?2025:trace.first.year,part==="day"?trace.first.month:1,
        part==="day"?trace.first.monthCode:"M01",...(ym?[]:[1])];
      assert.deepEqual(stamp(trace.next),fields,path);
      const clock = familyOut === "PlainDateTime"?[0,0,0,0,0,0]:[];
      assert.deepEqual(Array.from(args).slice(1),[...fields,...clock,name+" (after setting "+part+")",
        ...(ym?[undefined,undefined,null]:[])],path);
      const result = Reflect.apply(fn,self,args);
      trace.results.push(trace.next);
      trace.current = trace.next;
      trace.plain = trace.next = undefined;
      if (++trace.step === updates.length) {
        visits.push(trace);
        trace = undefined;
      }
      return result;
    });
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(trace,undefined,path);
    assert.equal(visits.length,keys.length,path);
    const cases = lexical(ctx,"cases");
    assert.equal(lexical(ctx,"calendar"),calendar,path);
    assert.deepEqual(Reflect.ownKeys(cases),keys,path);
    for (const [i,key] of keys.entries()) assert.equal(cases[key],visits[i].bag,path);
    assert.equal(lexical(ctx,"name"),keys.at(-1),path);
    assert.equal(lexical(ctx,"result"),visits.at(-1).bag,path);
    const scriptVar = calendar === "dangi" && (family === "PlainDate" || ym);
    for (const [i,field] of updates.entries()) {
      const id = "afterWith"+field[0].toUpperCase()+field.slice(1);
      assert.equal(Object.hasOwn(ctx,id),scriptVar,path);
      if (scriptVar) assert.equal(lexical(ctx,id),visits.at(-1).results[i],path);
      else assert.equal(lexical(ctx,"typeof "+id),"undefined",path);
    }
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
