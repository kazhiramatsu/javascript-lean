import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Script } from "node:vm";
import { firstDay } from "./temporal-epoch.mjs";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/with\/mutually-exclusive-fields-(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|hebrew|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)\.js$/;
export const isMerge = path => pattern.test(path);
const epoch = (y,m,d) => new Date(0).setUTCFullYear(y,m-1,d)/86400000;
const western = ["iso8601","gregory","japanese","buddhist","roc"];

// Decode the same ICU4X data rows as the kernel. Reject a dropped or
// repeated year at the first discontinuity.
let providers;
function tables() {
  if (providers) return providers;
  const file = readFileSync(new URL("../lean/ObjectTemporalCalendarData.lean",import.meta.url),"utf8");
  const result = new Map();
  for (const [name,key,count] of [["chinese","chinese",201],["dangi","dangi",201],["umm","islamic-umalqura",301]]) {
    const rows = file.split("def "+name+" : List Row := [")[1].split("]")[0];
    const all = [];
    let next;
    for (const [,d,b,a] of rows.matchAll(/\((-?\d+),(\d+),(\d+)\)/g)) {
      const start = Number(d), after = Number(a), mask = Number(b);
      if (next !== undefined) assert.equal(start,next,name);
      const count = after ? 13 : 12;
      assert.ok(after <= 12 && mask < 2**count,name);
      const widths = Array.from({length:count},(_,i)=>29+((mask>>i)&1));
      next = start+widths.reduce((a,b)=>a+b);
      all.push({start,widths,after});
    }
    assert.equal(all.length,count,name);
    result.set(key,all);
  }
  providers = result;
  return result;
}

function tishrei(y) {
  const molad = n => {
    const months = Math.floor((235*n-234)/19);
    const days = 29*months+Math.floor((12084+13753*months)/25920);
    return days+Number((3*(days+1))%7 < 3);
  };
  const start = molad(y);
  const delay = molad(y+1)-start === 356 ? 2 : start-molad(y-1) === 382 ? 1 : 0;
  return start + delay - 1373427 - 719163;
}

export function civilYear(calendar,y) {
  assert.ok(Number.isInteger(y) && y >= -10000 && y <= 10000);
  if (calendar === "islamic-umalqura" && (y < 1300 || y > 1600)) return civilYear("islamic-civil",y);
  // The civil proof derives the last pre-table year from the pinned
  // simplified rule. Check both native calendars independently below.
  if (y === 1899 && (calendar === "dangi" || calendar === "chinese")) {
    return {start:-25892,after:0,widths:[30,29,30,30,29,30,29,30,29,30,29,30]};
  }
  if (["dangi","chinese","islamic-umalqura"].includes(calendar)) {
    const plan = tables().get(calendar)[y-(calendar === "islamic-umalqura" ? 1300 : 1900)];
    assert.ok(plan,"unavailable calendar year "+calendar+"/"+y);
    return plan;
  }
  if (calendar === "hebrew") {
    assert.ok(y > 0);
    const start = tishrei(y), days = tishrei(y+1)-start, leap = days > 360;
    return { start, after:leap ? 5 : 0, widths:[30,days%10 === 5 ? 30 : 29,days%10 === 3 ? 29 : 30,
      29,30,...(leap ? [30] : []),29,30,29,30,29,30,29] };
  }
  if (calendar === "persian") assert.ok(y < 1502);
  const start = firstDay(calendar,y), days = firstDay(calendar,y+1)-start;
  if (western.includes(calendar))
    return {start,widths:[31,days-337,31,30,31,30,31,31,30,31,30,31]};
  if (calendar === "indian")
    return {start,widths:[days-335,31,31,31,31,31,30,30,30,30,30,30]};
  if (calendar === "persian")
    return {start,widths:[31,31,31,31,31,31,30,30,30,30,30,days-336]};
  if (calendar.startsWith("islamic-"))
    return {start,widths:[30,29,30,29,30,29,30,29,30,29,30,days-325]};
  return {start,widths:[...Array(12).fill(30),days-360]};
}

export function monthCode(plan,month) {
  const repeated = plan.after && month === plan.after+1;
  const code = plan.after && month > plan.after ? month-1 : month;
  return "M"+String(code).padStart(2,"0")+(repeated ? "L" : "");
}

function isoDay(date) {
  const iso = date.withCalendar("iso8601");
  return epoch(iso.year,iso.month,iso.day);
}

const checked = new Map();

export function validateYear(calendar,year) {
  const id = calendar+"/"+year;
  if (checked.has(id)) return checked.get(id);
  const plan = civilYear(calendar,year);
  let next = plan.start;
  for (const [index,width] of plan.widths.entries()) {
    const month = index+1, code = monthCode(plan,month);
    const day = n => Temporal.PlainDate.from({ calendar,year,month,day:n },{ overflow:"reject" });
    const first = day(1);
    assert.deepEqual([isoDay(first),first.daysInMonth,first.monthCode,first.monthsInYear],
      [next,width,code,plan.widths.length],id);
    next += width;
    assert.equal(isoDay(day(width)),next-1,id);
  }
  checked.set(id,plan);
  return plan;
}

export function checkCivilTables(full = false) {
  if (full) {
    for (const year of [1299,1601]) validateYear("islamic-umalqura",year);
    for (const year of [-621,-1,0,1,1501]) validateYear("persian",year);
    for (const [calendar,rows] of tables()) {
      const start = calendar === "islamic-umalqura" ? 1300 : 1900;
      if (start === 1900) validateYear(calendar,start-1);
      for (let i=0;i<rows.length;i++) validateYear(calendar,start+i);
    }
  }
  for (const cal of ["chinese","dangi"]) validateYear(cal,1981);
  validateYear("islamic-umalqura",1447);
}

export function verifyDate(value,family,calendar,path,midnight=false) {
  const [hour,minute]=midnight?[0,0]:[12,34];
  const ym = family === "PlainYearMonth", zoned = family === "ZonedDateTime";
  assert.equal(value.calendarId,calendar,path);
  if (calendar === "iso8601") assert.deepEqual([value.era,value.eraYear],[undefined,undefined],path);
  const plan = validateYear(calendar,value.year), {month,monthCode:code} = value;
  assert.equal(code,monthCode(plan,month),path);
  const day = ym ? 1 : value.day;
  const index = plan.start+plan.widths.slice(0,month-1).reduce((n,w) => n+w,0)+day-1;
  const iso = new Date(index*86400000).toISOString().split("T")[0];
  assert.equal(value.toString({calendarName:"always"}).slice(0,iso.length),iso,path);
  if (ym) assert.equal(isoDay(value.toPlainDate({day:1})),index,path);
  if (family === "PlainDateTime" || zoned) {
    assert.deepEqual([value.hour,value.minute,value.second,value.millisecond,value.microsecond,value.nanosecond],
      [hour,minute,0,0,0,0],path);
  }
  if (zoned) {
    assert.equal(value.timeZoneId,"UTC",path);
    assert.equal(value.epochNanoseconds,BigInt(index*86400+hour*3600+minute*60)*1000000000n,path);
  }
}

function lexical(ctx,id) {
  return new Script(id).runInContext(ctx,{ timeout:1000 });
}

// The unmodified first run and the instrumented second run have distinct
// intrinsics. Observe the identity of each input, result and helper argument.
export function observeMerge(row,script,original,ctx) {
  const path = row.path;
  const [,family,calendar] = path.match(pattern);
  const lunar = calendar === "chinese" || calendar === "dangi", jp = calendar === "japanese";
  const zoned = family === "ZonedDateTime";
  const id = jp ? "lastDayOfShowa" : "instance";
  const C = ctx.Temporal[family], P = C.prototype, options = [];
  const type = zoned ? "PlainDateTime" : family;
  const helpers = lexical(ctx,"TemporalHelpers");
  const attempts = [], values = [], projections = [], observed = [];
  let receiver, initial;
  const record = (v,o) => {
    assert.equal(Object.getPrototypeOf(v),P,path);
    assert.ok(!values.includes(v),path);
    values.push(v);
    assert.deepEqual(Object.keys(o),["overflow"],path);
    assert.equal(o.overflow,"reject",path);
    options.push(o);
    verifyDate(v,family,calendar,path);
    return v;
  };
  C.from = new Proxy(C.from,{
    apply(fn,self,args) {
      assert.equal(receiver,undefined,path);
      assert.equal(self,C,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0].calendar,calendar,path);
      receiver = record(Reflect.apply(fn,self,args),args[1]);
      initial = String(receiver);
      return receiver;
    }
  });
  P.with = new Proxy(P.with,{
    apply(fn,self,args) {
      assert.equal(self,receiver,path);
      assert.equal(String(self),initial,path);
      const keys = Object.keys(args[0]).sort().join("+");
      attempts.push(keys);
      let result;
      try { result = Reflect.apply(fn,self,args); }
      catch (error) {
        assert.equal(args.length,1,path);
        assert.equal(error.constructor,ctx.TypeError,path);
        throw error;
      }
      assert.equal(args.length,2,path);
      return record(result,args[1]);
    }
  });
  if (zoned) P.toPlainDateTime = new Proxy(P.toPlainDateTime,{
    apply(fn,self,args) {
      assert.equal(self,values[projections.length],path);
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,self,args);
      verifyDate(result,"PlainDateTime",calendar,path);
      projections.push(result);
      return result;
    }
  });
  const helper = "assert"+type;
  helpers[helper] = new Proxy(helpers[helper],{
    apply(fn,self,args) {
      const item = args[0];
      assert.equal(item,(zoned ? projections : values)[observed.length],path);
      assert.equal(Object.getPrototypeOf(item),ctx.Temporal[type].prototype,path);
      observed.push(item);
      return Reflect.apply(fn,self,args);
    }
  });
  script.runInContext(ctx,{timeout:1500});
  const success = lunar ? ["month","monthCode"] : jp ?
    [...(family === "PlainYearMonth" ? [] : ["day"]),"month","monthCode","year","year"] :
    ["era+eraYear","year","month","monthCode"];
  const errors = lunar ? ["era+eraYear"] : ["eraYear","era"];
  assert.deepEqual(attempts,[...success,...errors],path);
  assert.equal(values.length,success.length+1,path);
  assert.equal(observed.length,values.length,path);
  assert.equal(projections.length,zoned ? values.length : 0,path);
  assert.equal(lexical(ctx,id),receiver,path);
  assert.ok(options.every(o => o === options[0]),path);
  assert.equal(options[0],lexical(ctx,"options"),path);
  assert.equal(String(receiver),initial,path);
  assert.equal(String(lexical(original,id)),initial,path);
}
