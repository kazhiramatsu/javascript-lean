import assert from "node:assert/strict";
import { Script } from "node:vm";
import { monthCode, validateYear } from "./temporal-merge.mjs";

const shape = /^test\/intl402\/Temporal\/PlainMonthDay\/(from|prototype\/monthCode)\/(chinese|dangi)-calendar-dates\.js$/;
export function monthReferenceSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  return {profile:"temporalMonthReference",calendar:hit[2],perRow:hit[1]==="from",features:["Temporal"]};
}

const epoch = y => Date.UTC(y,0,1)/86400000;
const iso = day => new Date(day*86400000).toISOString().slice(0,10);

// Traverse month starts independently of the kernel's code-to-ordinal
// lookup. Validate the provider against the engine before the trace.
export function monthCatalogue(calendar) {
  const months = new Map();
  let cursor;
  const anchor = Temporal.PlainDate.from("1900-01-01").withCalendar(calendar).year;
  for (let y=anchor;y<anchor+145;y++) {
    const plan = validateYear(calendar,y);
    if (cursor === undefined) {
      cursor = plan.start;
      assert.ok(cursor<=epoch(1900));
    }
    assert.equal(plan.start,cursor);
    for (const [i,width] of plan.widths.entries()) {
      const key = monthCode(plan,i+1);
      if (!months.has(key)) months.set(key,[]);
      months.get(key).push({start:cursor,width});
      cursor+=width;
    }
    if (cursor>=epoch(2036)) break;
  }
  assert.ok(cursor>=epoch(2036));
  const reference = (code,day)=>{
    const hits = (months.get(code) ?? []).filter(x=>day>=1 && day<=x.width)
      .map(x=>x.start+day-1).filter(x=>epoch(1900)<=x && x<epoch(2036));
    assert.ok(hits.length>0,calendar+" "+code+" "+day);
    return iso(hits.filter(x=>x<epoch(1973)).at(-1) ?? hits[0]);
  };
  const maximum = code => {
    const records = months.get(code);
    assert.ok(records?.length,calendar+" "+code);
    return Math.max(...records.map(x=>x.width));
  };
  return {reference,maximum};
}

export function observeMonthReference(row,script,ctx) {
  const {path} = row, {calendar,perRow} = monthReferenceSite(path);
  const C = ctx.Temporal.PlainMonthDay, {reference} = monthCatalogue(calendar);
  const lexical = key => new Script(key).runInContext(ctx,{timeout:1000});
  const helpers = lexical("TemporalHelpers"), seen = new Set(), calls = [], restore = [];
  const invalid = ["codeReject","codeDefault"];
  const sequence = perRow?["ordinal","code",...invalid,"reject","limit"]:["ordinal","code","reject","limit"];
  const total = perRow?2:26;
  const actions = [...(perRow?[]:invalid),...Array(total).fill(sequence).flat()];
  function fresh(value,proto) {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!seen.has(value),path);
    seen.add(value);
    return value;
  }
  function observe(o,k,apply) {
    const original = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...original,value:new Proxy(original.value,{apply})});
    restore.push(()=>Object.defineProperty(o,k,original));
  }
  let visit;
  try {
    observe(C,"from",(fn,self,args)=>{
      const op = actions.shift();
      assert.ok(op,path);
      assert.equal(self,C,path);
      const [fields,opts] = args;
      const reject = op==="reject" || op==="codeReject";
      assert.equal(args.length,reject?2:1,path);
      fresh(fields,ctx.Object.prototype);
      assert.equal(fields.calendar,calendar,path);
      const byCode = op.startsWith("code");
      assert.deepEqual(Reflect.ownKeys(fields),byCode?["monthCode","day","calendar"]:
        ["year","month","day","calendar"],path);
      if (reject) {
        fresh(opts,ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(opts),["overflow"],path);
        assert.equal(opts.overflow,"reject",path);
      }
      if (op==="ordinal") {
        assert.equal(visit,undefined,path);
        visit = {year:fields.year,month:fields.month,day:fields.day,values:[],checked:0};
        visit.code = monthCode(validateYear(calendar,fields.year),fields.month);
      } else if (op==="code") {
        assert.equal(visit.checked,1,path);
        assert.equal(fields.monthCode,visit.code,path);
        assert.equal(fields.day,visit.day,path);
      } else {
        if (visit) assert.equal(visit.equal,true,path);
        assert.equal(fields.day,1,path);
        if (byCode) assert.equal(fields.monthCode,"M15",path);
        else {
          assert.equal(fields.year,visit.year,path);
          assert.equal(fields.month,15,path);
        }
      }
      if (reject || op==="codeDefault") {
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          fresh(error,ctx.RangeError.prototype);
          assert.equal(error.constructor,ctx.RangeError,path);
          throw error;
        }
        assert.fail(path);
      }
      const value = fresh(Reflect.apply(fn,self,args),C.prototype);
      const code = op==="limit"?"M12":visit.code;
      assert.deepEqual([value.monthCode,value.day,value.calendarId],[code,fields.day,calendar],path);
      const date = reference(code,fields.day);
      assert.equal(value.toString({calendarName:"always"}).slice(0,10),date,path);
      if (op==="limit") {
        calls.push(visit);
        visit = undefined;
      } else {
        visit.values.push(value);
        visit.ref = Number(date.slice(0,4));
      }
      return value;
    });
    observe(helpers,"assertPlainMonthDay",(fn,self,args)=>{
      assert.equal(self,helpers,path);
      assert.equal(args[0],visit.values[visit.checked],path);
      assert.deepEqual(Array.from(args).slice(1),[visit.code,visit.day,visit.checked?"md2":"md",visit.ref],path);
      const result = Reflect.apply(fn,self,args);
      visit.checked++;
      return result;
    });
    observe(C.prototype,"equals",(fn,self,args)=>{
      assert.equal(visit.checked,2,path);
      assert.equal(visit.equal,undefined,path);
      assert.equal(self,visit.values[0],path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],visit.values[1],path);
      visit.equal = Reflect.apply(fn,self,args);
      assert.equal(visit.equal,true,path);
      return visit.equal;
    });
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(actions.length,0,path);
    assert.equal(visit,undefined,path);
    assert.equal(calls.length,total,path);
    assert.equal(lexical("calendar"),calendar,path);
    const items = lexical(perRow?"monthDayCases":"leapMonthCases");
    assert.equal(items.length,total,path);
    for (const [i,a] of calls.entries()) {
      const b = fresh(items[i],ctx.Object.prototype);
      assert.deepEqual([a.year,a.month,a.code,a.day,a.ref],[b.year,b.month,b.monthCode,b.day,b.referenceYear],path);
    }
    for (const key of ["year","month","monthCode","day","referenceYear"])
      assert.equal(lexical(key),items.at(-1)[key],path);
  } finally {
    for (const f of restore.reverse()) f();
  }
}
