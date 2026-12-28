import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const pathPattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|ZonedDateTime)\/prototype\/daysInMonth\/basic-(buddhist|coptic|ethioaa|ethiopic|gregory|indian|islamic-civil|islamic-tbla|japanese|persian|roc)\.js$/;
export const isMonthLoop = path => pathPattern.test(path);

// Only the initial date is needed. The next date in the trace must
// follow by exactly the observed width, including across a leap month.
const midnight = (year,day=1) => Date.UTC(year,0,day)/86400000;
export function firstDay(calendar,y) {
  switch (calendar) {
    case "gregory": case "japanese": return midnight(y);
    case "buddhist": return midnight(y-543);
    case "roc": return midnight(y+1911);
    case "indian": return midnight(y+78,81);
    case "coptic": return 1824665-2440588+365*y+Math.floor(y/4);
    case "ethioaa": case "ethiopic":
      return 1723856-2440588+365*(y-5500)+Math.floor((y-5500)/4);
    case "islamic-civil": case "islamic-tbla":
      return (calendar === "islamic-civil" ? 1948440 : 1948439)-2440588+
        354*(y-1)+Math.floor((11*y+3)/30);
    case "persian": return 1948320-2440588+365*(y-1)+Math.floor((8*y+21)/33);
    default: throw new Error("unknown calendar "+calendar);
  }
}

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
  assert.equal(table.length,2,path);
  const [a,b] = table;
  assert.ok(+a[0] < +b[0],path);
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

export function observeMonths(row,source,script,original,helpers) {
  const path = row.path;
  const [,kind,calendar] = path.match(pathPattern);
  const head = source.match(/\bfor\s*\(\s*var\s+month\s*=\s*1\s*;\s*month\s*<\s*(\d+|daysInMonth\.length)\s*;\s*month\+\+\s*\)/);
  assert.ok(head,path);
  const limit = head[1] === "daysInMonth.length" ? null : Number(head[1]);
  inspect(globals.runInContext(original,{timeout:1000}),calendar,limit,path);

  // The unmodified Script has already completed. In a second realm
  // record receiver identity and assertion order without recomputing
  // either the getter or the template literal.
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness) helpers.get(name).runInContext(ctx,{timeout:1000});
  const events = watch.runInContext(ctx,{timeout:1000})(ctx.Temporal[kind]);
  script.runInContext(ctx,{timeout:1000});
  const result = globals.runInContext(ctx,{timeout:1000});
  inspect(result,calendar,limit,path);
  const used = new Set();
  const time = kind === "ZonedDateTime" ? "T12:34:00+00:00[UTC]" :
    kind === "PlainDateTime" ? "T12:34:00" : "";
  let i = 0;
  for (const [year,cells] of result.table) {
    let day = firstDay(calendar,+year);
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
