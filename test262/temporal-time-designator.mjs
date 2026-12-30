import assert from "node:assert/strict";
import { durationNS } from "./temporal-zone-bag.mjs";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(PlainTime|PlainDate|PlainDateTime|ZonedDateTime)\/(prototype\/)?(\w+)\/argument-string-(no-implicit-midnight|with-time-designator|time-designator-required-for-disambiguation)\.js$/;

export function timeDesignatorSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method,kind] = hit;
  const compare = method === "compare", factory = compare || method === "from";
  if (factory === !!proto) return;
  const wrapped = method === "toZonedDateTime";
  if (family === "PlainTime" ? !(factory || ["since","until","equals"].includes(method))
    : family === "PlainDate" ? !(wrapped || method === "toPlainDateTime")
    : method !== "withPlainTime") return;
  const mixed = kind.startsWith("time-designator"), single = kind === "no-implicit-midnight";
  const helper = mixed || (!single && (["from","since","until","toPlainDateTime"].includes(method)
    || family === "PlainDateTime"));
  return {family,method,wrapped,compare,factory,mixed,single,features:["Temporal","arrow-function"],
    profile:helper ? "temporalTimeDesignatorHelper" : "temporalTimeDesignator"};
}

export const timeConflictMessage = "Temporal error: Time is ambiguous with MonthDay";
const conflicts = new Map([
  ["test/built-ins/Temporal/PlainDate/prototype/toPlainDateTime/argument-string-time-designator-required-for-disambiguation.js","5834fbf6a90d858617ee7c64c30aef43936a6afb4377df465d2efcaea9ff5d21"],
  ["test/built-ins/Temporal/PlainDate/prototype/toZonedDateTime/argument-string-time-designator-required-for-disambiguation.js","090db06df9e9cc0bb52350e629812cdff9d70f7efb3bc8e9ab01284c3eb3ff76"],
  ["test/built-ins/Temporal/PlainDateTime/prototype/withPlainTime/argument-string-time-designator-required-for-disambiguation.js","8c9ec0697a3d6b4fe21e11279c23119cc0e2fbca1490c1569484dad0f2a21809"],
  ["test/built-ins/Temporal/PlainTime/compare/argument-string-time-designator-required-for-disambiguation.js","3761a876a6c4704e6457a1d2297f938c0cbb56b7e0037f0790181f65d597dadd"],
  ["test/built-ins/Temporal/PlainTime/from/argument-string-time-designator-required-for-disambiguation.js","adf9f823d55f58ada6b37e547a402adcc79ece7c3148bb808d7bdaf0c12e3060"],
  ["test/built-ins/Temporal/PlainTime/prototype/equals/argument-string-time-designator-required-for-disambiguation.js","3118ead40ba867f87ee32a878f2da2cd79af2552feaf5ed3c424b22e82559024"],
  ["test/built-ins/Temporal/PlainTime/prototype/since/argument-string-time-designator-required-for-disambiguation.js","e0b2c5f192133c0fb0853c902114a1b389bbc4fb1166b9f0b3c1e6e45c856653"],
  ["test/built-ins/Temporal/PlainTime/prototype/until/argument-string-time-designator-required-for-disambiguation.js","b16daa79c9823403a57b89626b866b1d24941d972f3b98341728653267332d05"],
  ["test/built-ins/Temporal/ZonedDateTime/prototype/withPlainTime/argument-string-time-designator-required-for-disambiguation.js","bfa3e1b75a9a4e05413ffccc3f43a85ef0a55c95ad794091d4e38115197bd1ad"],
]);
export const timeConflictFiles = [...conflicts.keys()];
export const timeConflict = path => conflicts.has(path);

export function validateTimeConflict(row,profile) {
  assert.equal(profile,"temporalTimeDesignatorHelper");
  assert.equal(timeConflict(row.path),true,row.path);
  assert.equal(row.sha256,conflicts.get(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Temporal","arrow-function"],
      ["temporalHelpers.js"],["assert.js","sta.js","temporalHelpers.js"]],row.path);
}

function monthDay(ctx,error) {
  return Object.getPrototypeOf(error) === ctx.RangeError.prototype &&
    error.constructor === ctx.RangeError && error.message === timeConflictMessage;
}

export function observeTimeConflict(row,script,ctx,fresh) {
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),error=>monthDay(ctx,error),row.path);
  observeTimeDesignator(row,script,fresh,true);
}

const ambiguous = ["2021-12","2021-12[-12:00]","1214","0229","1130","12-14","12-14[-14:00]",
  "202112","202112[UTC]"];
const difficult = ambiguous.concat(ambiguous.map(x=>x+"[u-ca=iso8601]"));
const plain = ["2021-13","202113","2021-13[-13:00]","202113[-13:00]","0000-00","000000",
  "0000-00[UTC]","000000[UTC]","120000","1314","13-14","1232","0230","0631","0000","00-00",
  "1200","2020-0101"];
const marked = ["00:30","0030","00:30:00","003000","00:30:00.000000000","003000.000000000"]
  .flatMap(x=>["T"+x,"t"+x]);

function clock(o) {
  const {hour,minute,second,millisecond,microsecond,nanosecond} = o;
  return BigInt((hour*60+minute)*60+second)*1000000000n+
    BigInt(millisecond*1000000+microsecond*1000+nanosecond);
}

function resultTime(x,path) {
  const raw = x.replace(/^[Tt]/,"").split(/[-[.]/)[0].replaceAll(":","");
  const match = /^(\d\d)(?:(\d\d)(\d\d)?)?$/.exec(raw);
  assert.ok(match,path);
  const [,h,m="00",s="00"] = match;
  return ((BigInt(h)*60n+BigInt(m))*60n+BigInt(s))*1000000000n;
}

export function observeTimeDesignator({path},script,ctx,disputed = false) {
  const {family,method,wrapped,compare,factory,mixed,single} = timeDesignatorSite(path);
  assert.equal(disputed,mixed,path);
  const T = ctx.Temporal, ctor = T[family];
  let escaped;
  if (disputed) {
    // The original Script stops on the first unexpected rejection. Check
    // the full helper roster independently without replacing its callback.
    for (const s of plain) {
      if (s === "120000" || s === "1200") {
        assert.throws(()=>T.PlainTime.from(s),e=>monthDay(ctx,e),path);
      } else if (s === "2020-0101") {
        assert.throws(()=>T.PlainTime.from(s),e=>Object.getPrototypeOf(e) === ctx.RangeError.prototype &&
          e.message === "Temporal error: Time is ambiguous with YearMonth",path);
      } else assert.equal(clock(T.PlainTime.from(s)),resultTime(s,path),path);
    }
  }
  const cases = single ? [["2019-10-01",false]] :
    mixed ? difficult.flatMap(x=>[[x,false],["T"+x,true],[" "+x,false]]).concat(plain.map(x=>[x,true])) :
    marked.map(x=>[x,true]);
  const rows = compare ? cases.flatMap(row=>[row,row]) : cases;
  const errors = new Set(), results = new Set(), sources = [];
  let cursor = 0, peer, checking = false, handled = 0;
  if (mixed) {
    for (const [name,expected] of [["plainTimeStringsAmbiguous",difficult],["plainTimeStringsUnambiguous",plain]]) {
      wrap(ctx.TemporalHelpers.ISO,name,(fn,self,args) => {
        assert.equal(self,ctx.TemporalHelpers.ISO,path);
        assert.equal(args.length,0,path);
        const out = Reflect.apply(fn,self,args);
        assert.deepEqual(Array.from(out),expected,path);
        sources.push(cursor);
        return out;
      });
    }
  }
  wrap(ctx.assert,"throws",(fn,receiver,args) => {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(checking,false,path);
    checking = true;
    const before = cursor, out = Reflect.apply(fn,receiver,args);
    assert.equal(cursor,before+1,path);
    checking = false;
    handled++;
    return out;
  });
  wrap(factory ? ctor : ctor.prototype,method,(fn,self,args) => {
    assert.equal(args.length,compare ? 2 : 1,path);
    if (factory) assert.equal(self,ctor,path);
    const index = compare ? cursor % 2 : 0;
    const [x,ok] = rows[cursor++];
    assert.equal(checking,!ok,path);
    if (wrapped) {
      assert.deepEqual(Reflect.ownKeys(args[0]),["plainTime","timeZone"],path);
      assert.equal(args[0].plainTime,x,path);
      assert.equal(args[0].timeZone,"UTC",path);
    } else assert.equal(args[index],x,path);
    if (method !== "from") {
      const other = compare ? args[1-index] : self;
      peer ??= other;
      assert.equal(peer,other,path);
      assert.equal(Object.getPrototypeOf(peer),ctor.prototype,path);
    }
    let value;
    try { value = Reflect.apply(fn,self,args); }
    catch (error) {
      if (disputed && ok && x === "120000") {
        assert.ok(monthDay(ctx,error),path);
        escaped = error;
        throw error;
      }
      assert.equal(ok,false,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.equal(ok,true,path);
    const n = resultTime(x,path);
    if (compare) {
      const delta = index ? clock(peer)-n : n-clock(peer);
      assert.equal(value,delta < 0n ? -1 : delta > 0n ? 1 : 0,path);
    } else if (method === "equals") {
      assert.equal(value,n === clock(peer),path);
    } else {
      assert.ok(!results.has(value) && value !== peer,path);
      results.add(value);
      if (method === "since" || method === "until") {
        assert.equal(Object.getPrototypeOf(value),T.Duration.prototype,path);
        assert.equal(durationNS(value,path),method === "since" ? clock(peer)-n : n-clock(peer),path);
      } else if (method === "from") {
        assert.equal(Object.getPrototypeOf(value),T.PlainTime.prototype,path);
        assert.equal(clock(value),n,path);
      } else {
        const zoned = wrapped || family === "ZonedDateTime";
        assert.equal(Object.getPrototypeOf(value),zoned ? T.ZonedDateTime.prototype : T.PlainDateTime.prototype,path);
        for (const k of ["year","month","day","calendarId"]) assert.equal(value[k],peer[k],path);
        assert.equal(clock(value),n,path);
        if (zoned) {
          assert.equal(value.timeZoneId,"UTC",path);
          assert.equal(value.epochNanoseconds,BigInt(Date.UTC(peer.year,peer.month-1,peer.day))*1000000n+n,path);
        }
      }
    }
    return value;
  });
  if (disputed) {
    assert.throws(()=>script.runInContext(ctx,{timeout:1000}),e=>escaped === e && monthDay(ctx,e),path);
    assert.equal(cursor,rows.findIndex(([x])=>x === "120000")+1,path);
  } else {
    script.runInContext(ctx,{timeout:1000});
    assert.equal(cursor,rows.length,path);
  }
  assert.equal(handled,rows.slice(0,cursor).filter(([,ok])=>!ok).length,path);
  assert.equal(errors.size,handled,path);
  if (mixed) assert.deepEqual(sources,[0,3*difficult.length*(compare ? 2 : 1)],path);
}
