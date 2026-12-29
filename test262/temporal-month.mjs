import { validateYear } from "./temporal-merge.mjs";
import { firstDay } from "./temporal-epoch.mjs";
import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathPattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/daysInMonth\/basic-(buddhist|coptic|ethioaa|ethiopic|gregory|indian|islamic-civil|islamic-tbla|japanese|persian|roc)\.js$/;
export const isMonthLoop = path => pathPattern.test(path);
const spanPattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/daysInMonth\/basic-(chinese|dangi|hebrew|islamic-umalqura)\.js$/;
export const spanProfile = path => spanPattern.test(path) ? "temporalSpan" : undefined;

const globals = new Script(`(() => {
  const entries = typeof sampleYears !== "undefined";
  const table = entries ? Object.entries(sampleYears) :
    [leapYear,commonYear].map(y => [y,typeof daysInMonth === "undefined" ? null : daysInMonth[y]]);
  return {
    calendar, table, entries, month, year:globalThis.year, days:globalThis.daysInMonth,
    ownYear:Object.hasOwn(globalThis,"year"), ownDays:Object.hasOwn(globalThis,"daysInMonth")
  };
})()`);

const watch = new Script(`(C => {
  const from = C.from, proto = C.prototype, show = proto.toString;
  const get = Object.getOwnPropertyDescriptor(proto,"daysInMonth").get;
  const same = assert.sameValue, events = [];
  C.from = function (bag) {
    const value = Reflect.apply(from,this,arguments);
    events.push(["from",value,bag,arguments.length]);
    return value;
  };
  Object.defineProperty(proto,"daysInMonth",{configurable:true,get() {
    const result = Reflect.apply(get,this,[]);
    events.push(["get",this,result]);
    return result;
  }});
  proto.toString = function () {
    const text = Reflect.apply(show,this,arguments);
    events.push(["print",this,text,arguments.length]);
    return text;
  };
  assert.sameValue = function (...args) {
    events.push(["assert",month,...args]);
    return Reflect.apply(same,this,args);
  };
  return events;
})`);

function inspect(glob,calendar,limit,path) {
  const {table,entries,days} = glob;
  assert.equal(glob.calendar,calendar,path);
  assert.equal(table.length,calendar === "hebrew" ? 6 : 2,path);
  const b = table.at(-1);
  for (let i=1;i<table.length;i++) assert.ok(+table[i-1][0] < +table[i][0],path);
  const computed = !entries && b[1] !== null;
  assert.equal(glob.ownDays,entries,path);
  assert.equal(glob.ownYear,!computed,path);
  if (entries) assert.equal(days,b[1],path);
  if (!computed) assert.equal(glob.year,b[0],path);
  assert.equal(glob.month,limit ?? b[1].length,path);
  for (const [y,row] of table) {
    assert.equal(typeof y,entries ? "string" : "number",path);
    const stop = limit ?? row.length;
    assert.ok(1 < stop && stop <= 14,path);
  }
}

export function observeMonths(row,source,script,original,ctx) {
  const path = row.path;
  const span = spanProfile(path);
  const [,kind,calendar] = path.match(span ? spanPattern : pathPattern);
  const head = source.match(/\bfor\s*\(\s*var\s+month\s*=\s*1\s*;\s*month\s*<\s*(\d+|daysInMonth\.length)\s*;\s*month\+\+\s*\)/);
  assert.ok(head,path);
  const limit = head[1] === "daysInMonth.length" ? null : Number(head[1]);
  const before = globals.runInContext(original,{timeout:1000});
  if (span) assert.equal(before.entries,true,path);
  inspect(before,calendar,limit,path);

  // The unmodified Script has already completed. In a second realm
  // record receiver identity and assertion order without recomputing
  // either the getter or the template literal.
  const events = watch.runInContext(ctx,{timeout:1000})(ctx.Temporal[kind]);
  script.runInContext(ctx,{timeout:1000});
  const result = globals.runInContext(ctx,{timeout:1000});
  inspect(result,calendar,limit,path);
  const used = new Set();
  const time = kind === "ZonedDateTime" ? "T12:34:00+00:00[UTC]" :
    kind === "PlainDateTime" ? "T12:34:00" : "";
  let i = 0;
  for (const [year,cells] of result.table) {
    const plan = span ? validateYear(calendar,+year) : undefined;
    let day = plan?.start ?? firstDay(calendar,+year);
    for (let m=1; m<(limit ?? cells.length); m++) {
      const [tag,item,bag,argc] = events[i++];
      assert.equal(tag,"from",path);
      assert.equal(argc,1,path);
      assert.ok(!used.has(item) && !used.has(bag),path);
      used.add(item);
      used.add(bag);
      assert.equal(Object.getPrototypeOf(item),ctx.Temporal[kind].prototype,path);
      const fields = {year,month:m};
      if (kind !== "PlainYearMonth") fields.day = 1;
      fields.calendar = calendar;
      if (time) Object.assign(fields,{hour:12,minute:34});
      if (kind === "ZonedDateTime") fields.timeZone = "UTC";
      assert.deepEqual({...bag},fields,path);
      const [get,self,width] = events[i++];
      assert.equal(get,"get",path);
      assert.equal(self,item,path);
      assert.ok(Number.isInteger(width) && width > 0 && width <= 31,path);
      if (plan) {
        assert.equal(width,plan.widths[m-1],path);
        assert.deepEqual([item.calendarId,item.year,item.month],[calendar,+year,m],path);
      }
      if (cells) assert.equal(width,cells[m-1],path);
      const [print,receiver,text,arity] = events[i++];
      assert.equal(print,"print",path);
      assert.equal(receiver,item,path);
      assert.equal(arity,0,path);
      const date = new Date(day*86400000).toISOString().split("T")[0];
      assert.equal(text,date+time+"[u-ca="+calendar+"]",path);
      assert.deepEqual([...events[i++]],["assert",m,width,width,text],path);
      day += width;
    }
  }
  assert.equal(events.length,i,path);
}
