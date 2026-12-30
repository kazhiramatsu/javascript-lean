import assert from "node:assert/strict";
import { Script } from "node:vm";
import { monthCode, validateYear } from "./temporal-merge.mjs";
import { monthCatalogue } from "./temporal-month-reference.mjs";

const base = "test/intl402/Temporal/PlainMonthDay/from/";
const western = ["buddhist","gregory","japanese","roc"];
const short = ["coptic","ethiopic","ethioaa"];
const lunar = ["chinese","dangi"];
const pairs = ["islamic-civil","islamic-tbla","islamic-umalqura"];
const normal = [...western,...short,...lunar,...pairs,"persian","indian"];
export function monthCapSite(path) {
  if (!path.startsWith(base)) return;
  const file = path.slice(base.length);
  const leap = file.endsWith("-30-day-leap-months.js");
  const suffix = leap?"-30-day-leap-months.js":"-month-codes.js";
  if (!file.endsWith(suffix)) return;
  const calendar = file.slice(0,-suffix.length);
  if (!(leap?lunar:normal).includes(calendar)) return;
  const features = leap && calendar==="dangi"?["Temporal"]:["Temporal","Intl.Era-monthcode"];
  return {profile:"temporalMonthCap",calendar,leap,features};
}

// Independently enumerate month starts and compare complete ISO payloads.
// Existence in this window suffices for a positive witness. The separate
// universal upper bound and impossibility proofs live in MonthCap.
export function observeMonthCap(row,script,ctx) {
  const {path} = row, {calendar,leap} = monthCapSite(path);
  const C = ctx.Temporal.PlainMonthDay;
  const {reference,maximum} = monthCatalogue(calendar);
  const lexical = key => new Script(key).runInContext(ctx,{timeout:1000});
  const helpers = lexical("TemporalHelpers");
  const seen = new Set(), restore = [], visits = [];
  const byNumber = western.includes(calendar), extra = short.includes(calendar);
  const ordinaryLunar = !leap && lunar.includes(calendar);
  const implicit = ordinaryLunar || (leap && calendar==="chinese");
  const count = leap ? 5 : extra ? 13 : 12;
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
  const own = (obj,keys) => {
    assert.deepEqual(Reflect.ownKeys(obj),keys,path);
    for (const key of keys) {
      const d = Object.getOwnPropertyDescriptor(obj,key);
      assert.ok(d.configurable && d.enumerable && d.writable && Object.hasOwn(d,"value"),path);
    }
  };
  let visit, pending;
  try {
    observe(C,"from",(fn,self,args)=>{
      assert.equal(self,C,path);
      assert.equal(pending,undefined,path);
      const [fields,opts] = args;
      fresh(fields,ctx.Object.prototype);
      assert.equal(fields.calendar,calendar,path);
      if (!visit) {
        const last = extra && visits.length===12;
        const steps = [...(leap||last?[]:["first"]),...(byNumber?["ordinal"]:[]),
          ...(ordinaryLunar?["day29"]:[]),"max","constrain","reject"];
        const code = fields.monthCode;
        assert.equal(code.endsWith("L"),leap,path);
        if (last) assert.equal(code,"M13",path);
        visit = {steps,code,top:maximum(code)};
      }
      const action = visit.steps.shift(), {code,top} = visit;
      const explicit = action==="reject" || (action==="constrain" && !implicit);
      const expected = {first:1,ordinal:1,day29:29,max:top,constrain:top+1,reject:top+1}[action];
      assert.equal(fields.day,expected,path);
      assert.equal(args.length,explicit?2:1,path);
      if (explicit) {
        own(fresh(opts,ctx.Object.prototype),["overflow"]);
        assert.equal(opts.overflow,action,path);
      }
      if (action==="ordinal") {
        own(fields,["calendar","year","month","day"]);
        const z = validateYear(calendar,fields.year);
        assert.equal(monthCode(z,fields.month),code,path);
        assert.ok(z.widths[fields.month-1]>=fields.day,path);
        visit.month = fields.month;
      } else {
        own(fields,["calendar","monthCode","day"]);
        assert.equal(fields.monthCode,code,path);
      }
      if (action==="reject") {
        assert.equal(visit.steps.length,0,path);
        assert.equal(visit.equal,leap?true:undefined,path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          fresh(error,ctx.RangeError.prototype);
          assert.equal(error.constructor,ctx.RangeError,path);
          visits.push(visit);
          visit = undefined;
          throw error;
        }
        assert.fail(path);
      }
      const value = fresh(Reflect.apply(fn,self,args),C.prototype);
      const day = action==="constrain"?top:fields.day;
      const date = reference(code,day);
      assert.deepEqual([value.monthCode,value.day,value.calendarId],[code,day,calendar],path);
      assert.equal(value.toString({calendarName:"always"}).slice(0,10),date,path);
      const year = Number(date.slice(0,4));
      if (action==="max") {
        visit.value = value;
        visit.year = year;
      } else if (action==="constrain") {
        visit.adjusted = value;
        assert.equal(visit.year,year,path);
      }
      const withYear = extra || lunar.includes(calendar) ||
        (pairs.includes(calendar) && top===30 && action!=="first");
      pending = {value,code,day,year,withYear};
      return value;
    });
    observe(helpers,"assertPlainMonthDay",(fn,self,args)=>{
      const {value,code,day,year,withYear} = pending;
      assert.equal(self,helpers,path);
      assert.equal(args.length,withYear?5:4,path);
      assert.equal(args[0],value,path);
      assert.deepEqual([args[1],args[2],args[4]??1972],[code,day,year],path);
      assert.equal(typeof args[3],"string",path);
      const answer = Reflect.apply(fn,self,args);
      pending = undefined;
      return answer;
    });
    observe(C.prototype,"equals",(fn,self,args)=>{
      assert.ok(leap && !visit.equal && !pending,path);
      assert.equal(self,visit.adjusted,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],visit.value,path);
      visit.equal = Reflect.apply(fn,self,args);
      assert.equal(visit.equal,true,path);
      return visit.equal;
    });
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(visit,undefined,path);
    assert.equal(pending,undefined,path);
    assert.equal(visits.length,count,path);
    assert.equal(lexical("calendar"),calendar,path);
    const dense = list => {
      fresh(list,ctx.Array.prototype);
      assert.deepEqual(Reflect.ownKeys(list),[...Array.from({length:list.length},(_,i)=>String(i)),"length"],path);
      return Array.from(list);
    };
    const codes = name => dense(lexical(name));
    const expected = visits.map(x=>x.code);
    if (byNumber) {
      const rows = dense(helpers.ISOMonths);
      assert.equal(rows.length,count,path);
      for (const [i,v] of visits.entries()) {
        const a = fresh(rows[i],ctx.Object.prototype);
        own(a,["month","monthCode","daysInMonth"]);
        assert.deepEqual([a.month,a.monthCode,a.daysInMonth],[v.month,v.code,v.top],path);
      }
    } else if (lunar.includes(calendar)) {
      const rows = codes("monthCodesWithYears"), prop = leap?"referenceYear":"referenceYear30";
      assert.equal(rows.length,count,path);
      for (const [i,v] of visits.entries()) {
        const a = fresh(rows[i],ctx.Object.prototype);
        own(a,["monthCode",prop]);
        assert.deepEqual([a.monthCode,a[prop]],[v.code,v.year],path);
      }
      if (leap && calendar==="dangi") assert.equal(lexical("day"),30,path);
    } else if (pairs.includes(calendar)) {
      const optional = calendar!=="islamic-umalqura";
      const rows = codes(optional?"monthsWith30Days":"allMonths");
      for (const [i,a] of rows.entries()) {
        const xs = dense(a), v = visits[i];
        assert.ok(xs.length===2 || (optional && xs.length===1),path);
        assert.deepEqual([xs[0],xs[1]??1972,30],[v.code,v.year,v.top],path);
      }
      const rest = optional?codes("monthsWith29Days"):[];
      assert.deepEqual(rest,expected.slice(rows.length),path);
    } else if (extra) {
      assert.deepEqual(codes("regularMonthCodes"),expected.slice(0,-1),path);
      assert.equal(lexical("pmdM13Day6"),visits.at(-1).value,path);
      assert.equal(lexical("constrained"),visits.at(-1).adjusted,path);
    } else {
      assert.deepEqual([...codes("monthsWith31Days"),...codes("monthsWith30Days")],expected,path);
    }
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
