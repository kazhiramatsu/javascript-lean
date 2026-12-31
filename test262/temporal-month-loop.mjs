import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/monthCode\/no-leap-months\.js$/;

export function monthLoopSite(path) {
  const match = pattern.exec(path);
  if (match) return {family:match[1],profile:"temporalMonthLoop",features:["Temporal"]};
}

const globals = new Script("({T:Temporal,H:assert,strings:String.prototype})");

export function observeMonthLoop({path},script,ctx) {
  const {family} = monthLoopSite(path);
  const {T,H,strings} = globals.runInContext(ctx,{timeout:1000});
  const C = T[family];
  const bags = new Set(), dates = new Set();
  let done = 0, pending, code, result;
  const expected = () => {
    const year = 1970+Math.floor(done/12), month = 1+done%12;
    assert.equal(ctx.year,year,path);
    assert.equal(ctx.month,month,path);
    const values = {year,month};
    if (family !== "PlainYearMonth") values.day = 1;
    if (family === "PlainDateTime" || family === "ZonedDateTime") {
      values.hour = 12;
      values.minute = 34;
    }
    if (family === "ZonedDateTime") values.timeZone = "UTC";
    return values;
  };
  wrap(C,"from",(f,self,args)=>{
    assert.equal(self,C,path);
    assert.equal(pending,undefined,path);
    assert.equal(args.length,1,path);
    const bag = args[0];
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    const values = expected();
    assert.deepEqual(Reflect.ownKeys(bag),Object.keys(values),path);
    for (const k of Object.keys(values)) assert.equal(bag[k],values[k],path);
    const out = Reflect.apply(f,self,args);
    assert.ok(!dates.has(out),path);
    assert.equal(Object.getPrototypeOf(out),C.prototype,path);
    assert.equal(out.calendarId,"iso8601",path);
    assert.equal(out.year,values.year,path);
    assert.equal(out.month,values.month,path);
    dates.add(out);
    return pending = out;
  });
  const d = Object.getOwnPropertyDescriptor(C.prototype,"monthCode");
  assert.equal(typeof d?.get,"function",path);
  assert.deepEqual([d.set,d.enumerable,d.configurable],[undefined,false,true],path);
  Object.defineProperty(C.prototype,"monthCode",{...d,get:new Proxy(d.get,{apply(f,self,args) {
    assert.equal(self,pending,path);
    assert.equal(args.length,0,path);
    assert.equal(code,undefined,path);
    code = Reflect.apply(f,self,args);
    assert.equal(code,"M"+String(expected().month).padStart(2,"0"),path);
    return code;
  }})});
  wrap(strings,"endsWith",(f,self,args)=>{
    assert.equal(self,code,path);
    assert.equal(result,undefined,path);
    assert.deepEqual(Array.from(args),["L"],path);
    return result = Reflect.apply(f,self,args);
  });
  wrap(H,"sameValue",(f,self,args)=>{
    assert.equal(self,H,path);
    assert.ok(pending && code,path);
    assert.equal(result,false,path);
    assert.deepEqual(Array.from(args),[false,false],path);
    done++;
    pending = code = result = undefined;
    return Reflect.apply(f,self,args);
  });
  script.runInContext(ctx,{timeout:2500});
  assert.deepEqual([bags.size,dates.size,done,ctx.year,ctx.month,pending],
    [60,60,60,1975,13,undefined],path);
  assert.equal(Object.hasOwn(ctx,"date"),false,path);
}
