import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { readFileSync } from "node:fs";
import { checkCalendars, checkRegions, observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";
import { clockVerdict } from "./temporal-clock.mjs";
import { firstDay } from "./temporal-epoch.mjs";
import { signatures, validateReceivers } from "./temporal-api.mjs";

test("signature extraction separates required arguments, optional parameters and accessors", () => {
  const heading = (section,s) => '<h1><span class="secnum">'+section+'</span> '+s+'</h1>';
  const reference = heading("1.2.1","Temporal.Instant ( . . . )");
  const from = heading("8.2.1","Temporal.Instant.from ( <var>arg</var> [ , <var>opt</var> ] )");
  const opt = heading("8.3.1","Temporal.Instant.prototype.toString ( [ <var>opt</var> ] )");
  const getter = heading("8.3.2","get Temporal.Instant.prototype.epochMilliseconds");
  const ctor = heading("8.1.1","Temporal.Instant ( <var>n</var> )");
  const row = signatures(reference+from+opt+getter+ctor).get("Instant");
  assert.deepEqual(row.methods,new Map([["static 1",["from"]],["instance 0",["toString"]]]));
  assert.deepEqual(row.getters,["epochMilliseconds"]);
  assert.equal(row.ctor,1);
  assert.throws(() => signatures(from+from));
  assert.throws(() => signatures(heading("8.1.2","Temporal.Unknown.from ( )")));
});

test("receiver rules fail closed when the algorithm order or brand changes", () => {
  function clause(section, heading, body) {
    return '<emu-clause><h1><span class="secnum">'+section+'</span> '+heading+
      '</h1><emu-alg>'+body+'</emu-alg></emu-clause>';
  }
  const check = "Let t be the this value.Perform ?&nbsp;RequireInternalSlot(t, [[InitializedTemporalDate]]).";
  const method = clause("3.3.1","Temporal.PlainDate.prototype.add ( <var>n</var> )",check);
  const getter = clause("3.3.2","get Temporal.PlainDate.prototype.year",check);
  const unconditional = clause("3.3.3","Temporal.PlainDate.prototype.valueOf ( )","Throw a TypeError exception.");
  const original = method+getter+unconditional;
  const rows = signatures(original);
  assert.deepEqual(validateReceivers(original,rows),{ checked:2,unconditional:1 });
  for (const edit of [
    original.replace("TemporalDate","TemporalTime"),
    original.replace("Perform","Read the arguments.Perform"),
    original.replace("Slot(t,","Slot(a,"),
    original.replace("TypeError","RangeError"),
    original+getter, method+unconditional,
  ]) assert.throws(() => validateReceivers(edit,rows));
});

test("host calendars stay inside the Lean availability bound", () => {
  checkCalendars(["iso8601"]);
  checkCalendars(["gregory","islamicc","islamic-civil","iso8601"]);
  assert.throws(() => checkCalendars(["buddhist"]),/missing ISO/);
  assert.throws(() => checkCalendars(["iso8601","unlisted"]),/unmodeled/);
});

test("calendar and infinity loops require their own features and helper order", () => {
  const { row } = example();
  const base = { ...row,includes:[],harness:["assert.js","sta.js"] };
  const typed = { ...base,path:"test/built-ins/Temporal/PlainDate/from/argument-propertybag-calendar-wrong-type.js",
    features:["BigInt","Symbol","Temporal"] };
  temporalMetadata(typed,"temporalCalendar");
  assert.throws(() => temporalMetadata({ ...typed,features:["Temporal"] },"temporalCalendar"));
  const zero = { ...base,path:"test/built-ins/Temporal/PlainDate/from/argument-propertybag-calendar-year-zero.js",
    features:["Temporal","arrow-function"] };
  temporalMetadata(zero,"temporalCalendar");
  assert.throws(() => temporalMetadata({ ...zero,features:typed.features },"temporalCalendar"));
  const includes = ["compareArray.js","temporalHelpers.js"];
  const infinity = { ...base,path:"test/built-ins/Temporal/PlainDate/from/infinity-throws-rangeerror.js",
    includes,harness:[...base.harness,...includes] };
  temporalMetadata(infinity,"temporalInfinity");
  const era = { ...infinity,path:infinity.path.replace("built-ins","intl402") };
  temporalMetadata(era,"temporalEra");
  assert.throws(() => temporalMetadata(era,"temporalInfinity"));
  assert.throws(() => temporalMetadata(infinity,"temporalEra"));
  assert.throws(() => temporalMetadata({ ...era,features:[] },"temporalEra"));
  assert.throws(() => temporalMetadata({ ...era,harness:base.harness },"temporalEra"));
  assert.throws(() => temporalMetadata({ ...infinity,includes:includes.toReversed() },"temporalInfinity"));
});

const harness = new Map([["assert.js",""],["sta.js",""],["propertyHelper.js",""]]);
function example() {
  const source = `const target = Temporal.Duration.compare;
    if (!Object.hasOwn(target, "length") || target.length !== 2) throw new Error("missing length");
    if (!Reflect.deleteProperty(target, "length")) throw new Error("not configurable");`;
  const row = { path:"test/built-ins/Temporal/Duration/compare/isolation.js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["Temporal"],
    harness:[...harness.keys()],includes:["propertyHelper.js"],
    sha256:createHash("sha256").update(source).digest("hex") };
  return { row,source,profile:"temporalProperty" };
}

test("getter inspection does not assume propertyHelper.js is installed", () => {
  const { row } = example();
  assert.throws(() => temporalMetadata(row,"temporalGetter"));
  temporalMetadata({ ...row, includes:[], harness:["assert.js","sta.js"] },"temporalGetter");
});

test("a property deleted in one Temporal realm is present again in the next",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const item = example();
  assert.deepEqual(observeTemporal([item],harness),
    { node:temporalNode,files:1,observations:2 });
  assert.throws(() => observeTemporal([item,item],harness));
  assert.throws(() => observeTemporal([{ ...item, source:item.source+" " }],harness));
  assert.throws(() => observeTemporal([item],new Map()));
});

test("ISO controls require a local RangeError for each call and exercise both comparison orders",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const lean = readFileSync(new URL("../tests/Test262TemporalInvalidTests.lean",import.meta.url),"utf8");
  const scripts = [...lean.matchAll(/^theorem (\w+) : checked r#"([^\n]*)"# = some true := by kernel_rfl$/gm)];
  const counts = new Map(Object.entries({
    unknown:1, criticalFirst:1, criticalLast:1, twoZones:1, minus:1, early:2,
    late:1, options:5, fields:1, repeatedFirst:2, zuluSecond:2,
  }));
  assert.deepEqual(scripts.map(m => m[1]),[...counts.keys()]);
  const controls = new Map([
    ["sta.js",""],
    ["assert.js",`let calls = 0;
    const assert = { throws(C,fn) {
      if (C !== RangeError) throw new Error("incorrect exception class");
      try { fn(); } catch (e) {
        if (Object.getPrototypeOf(e) !== C.prototype || e.constructor !== C) throw e;
        calls++;
        return;
      }
      throw new Error("normal completion");
    } };`],
  ]);
  const cases = scripts.map(([,id,body]) => {
    const source = body + "\nif (calls !== "+counts.get(id)+') throw new Error("missing call");';
    const row = { ...example().row, path:"test/built-ins/Temporal/control/"+id+".js",
      includes:[],harness:["assert.js","sta.js"],sha256:createHash("sha256").update(source).digest("hex") };
    return { row,source,profile:"temporalInvalid" };
  });
  assert.deepEqual(observeTemporal(cases,controls),
    { node:temporalNode,files:cases.length,observations:2*cases.length });
});

test("Temporal text records require exactly the declared helper", () => {
  const plain = { ...example().row, includes:[],harness:["assert.js","sta.js"] };
  const helpers = { ...plain,includes:["temporalHelpers.js"],harness:[...plain.harness,"temporalHelpers.js"] };
  temporalMetadata(plain,"temporalText");
  temporalMetadata(helpers,"temporalTextHelper");
  assert.throws(() => temporalMetadata(plain,"temporalTextHelper"));
  assert.throws(() => temporalMetadata(helpers,"temporalText"));
  assert.throws(() => temporalMetadata({ ...helpers, harness:plain.harness },"temporalTextHelper"));
});

test("native ISO parsing distinguishes wrong observations, invalid strings and zone identity",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const lean = readFileSync(new URL("../tests/Test262TemporalTextTests.lean",import.meta.url),"utf8");
  const scripts = [...lean.matchAll(/^theorem (\w+) : checked r#"([^\n]*)"# = some (true|false) := by kernel_rfl$/gm)]
    .filter(([, , source]) => !source.includes("TemporalHelpers."));
  const controls = new Map([["sta.js",""],["assert.js",`
    class Mismatch extends Error {}
    let calls = 0;
    const assert = { sameValue(a,b) { calls++; if (!Object.is(a,b)) throw new Mismatch(); } };
  `]]);
  const malformed = new Set(["noOffset","critical","invalid"]);
  const cases = scripts.map(([,id,body,expected]) => {
    const expectedError = expected === "true" ? "null" : malformed.has(id) ? "RangeError" : "Mismatch";
    const calls = malformed.has(id) ? 0 : ["both","lateFailure"].includes(id) ? 2 : 1;
    const source = "let outcome = null; try {" + body + "} catch (e) { outcome = e.constructor; }" +
      "if (outcome !== " + expectedError + " || calls !== " + calls + ") throw new Error('wrong outcome');";
    const row = { ...example().row, path:"test/built-ins/Temporal/control/"+id+".js",
      includes:[],harness:["assert.js","sta.js"],sha256:createHash("sha256").update(source).digest("hex") };
    return { row,source,profile:"temporalText" };
  });
  assert.equal(cases.length,16);
  assert.deepEqual(observeTemporal(cases,controls),
    { node:temporalNode,files:cases.length,observations:2*cases.length });
});

function yearCase(tail = "") {
  const source = `const calendar = "gregory";
    const options = { overflow: "reject" };
    for (var year = 1999; year < 2002; year++) {
      const date = Temporal.PlainDate.from({ year, month: 1, calendar, day: 1 });
      assert.sameValue(date.monthsInYear, 12);
      ${tail}
    }`;
  const row = { ...example().row,includes:[],harness:["assert.js","sta.js"],
    path:"test/intl402/Temporal/PlainDate/prototype/monthsInYear/basic-gregory.js",
    features:["Temporal","Intl.Era-monthcode"],sha256:createHash("sha256").update(source).digest("hex") };
  return { row,source,profile:"temporalYear" };
}

test("annual calendars require a supported identifier, object and feature set", () => {
  const { row } = yearCase();
  temporalMetadata(row,"temporalYear");
  assert.throws(() => temporalMetadata(row,"temporalEra"));
  assert.throws(() => temporalMetadata({...row,features:["Temporal"]},"temporalYear"));
  for (const [from,to] of [["gregory","islamic-umalqura"],["intl402","built-ins"],
      ["PlainDate","PlainTime"],["monthsInYear","dayOfWeek"]])
    assert.throws(() => temporalMetadata({...row,path:row.path.replace(from,to)},"temporalYear"));
});

test("a second realm detects skipped assertions in annual calendar loops",
    { skip: !process.env.TEST262_TEMPORAL_NODE }, () => {
  const helpers = new Map([["sta.js",""],["assert.js",`const assert = { sameValue(a,b) {
    if (!Object.is(a,b)) throw new Error("unexpected annual result");
  }};`]]);
  assert.deepEqual(observeTemporal([yearCase()],helpers),{node:temporalNode,files:1,observations:2});
  assert.throws(() => observeTemporal([yearCase("if (year === 1999) year++;")],helpers));
  assert.throws(() => observeTemporal([yearCase("assert.sameValue(12,12);")],helpers));
});

test("Ethiopian year labels agree only after the 5500-year shift", () => {
  const iso = Date.UTC(1970,8,11)/86400000;
  assert.equal(firstDay("ethiopic",1963),iso);
  assert.equal(firstDay("ethioaa",7463),iso);
  assert.notEqual(firstDay("ethiopic",7463),iso);
  assert.equal(firstDay("islamic-civil",1390)-firstDay("islamic-tbla",1390),1);
  assert.throws(() => firstDay("unknown",2000));
});

function monthCase(message = "String(date)") {
  const source = `const calendar = "gregory";
    const options = { overflow:"reject" };
    const sampleYears = {2000:[31,29,0],2100:[31,28,0]};
    for (var [year, daysInMonth] of Object.entries(sampleYears)) {
      for (var month=1; month<daysInMonth.length; month++) {
        const date = Temporal.PlainDate.from({ year, month, day:1, calendar });
        assert.sameValue(date.daysInMonth,daysInMonth[month-1],${message});
      }
    }`;
  const row = { ...yearCase().row,path:"test/intl402/Temporal/PlainDate/prototype/daysInMonth/basic-gregory.js",
    sha256:createHash("sha256").update(source).digest("hex") };
  return { row,source,profile:"temporalMonth" };
}

test("month loops cannot use the annual observer", () => {
  const {row} = monthCase();
  temporalMetadata(row,"temporalMonth");
  assert.throws(() => temporalMetadata(row,"temporalYear"));
  assert.throws(() => temporalMetadata(yearCase().row,"temporalMonth"));
  assert.throws(() => temporalMetadata({...row,features:["Temporal"]},"temporalMonth"));
});

test("check the message conversion even when the first two arguments agree",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const helpers = new Map([["sta.js",""],["assert.js",`const assert = {sameValue(a,b) {
    if (!Object.is(a,b)) throw new Error("wrong month width");
  }};`]]);
  assert.deepEqual(observeTemporal([monthCase()],helpers),{node:temporalNode,files:1,observations:2});
  // The annual trace stringifies dates inside from. If the next trace
  // reuses that constructor it sees a spurious print before its first call.
  for (const cases of [[yearCase(),monthCase()],[monthCase(),yearCase()]])
    assert.deepEqual(observeTemporal(cases,helpers),{node:temporalNode,files:2,observations:4});
  assert.throws(() => observeTemporal([monthCase("'other'")],helpers));
  assert.throws(() => observeTemporal([monthCase("String(date) + '!'")],helpers));
});

function nowCase(source) {
  const row = { ...yearCase().row,path:"test/built-ins/Temporal/Now/instant/return-value-distinct.js",
    features:["Temporal"],sha256:createHash("sha256").update(source).digest("hex") };
  return {row,source,profile:"temporalNow"};
}

test("clock comparisons and other helpers cannot enter the fresh-object profile", () => {
  const {row} = nowCase("");
  temporalMetadata(row,"temporalNow");
  for (const other of [{features:["BigInt","Temporal"]},{includes:["temporalHelpers.js"]},
      {path:row.path.replace("-distinct","-value")},{path:row.path.replace("instant/","plainTimeISO/")}])
    assert.throws(() => temporalMetadata({...row,...other},"temporalNow"));
});

test("Temporal.Now checks call count and argument presence in a separate realm",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const helpers = new Map([["sta.js",""],["assert.js",""]]);
  const call = "Temporal.Now.instant();";
  assert.deepEqual(observeTemporal([nowCase(call+call)],helpers),{node:temporalNode,files:1,observations:2});
  assert.throws(() => observeTemporal([nowCase(call)],helpers));
  assert.throws(() => observeTemporal([nowCase(call+"Temporal.Now.instant(undefined);")],helpers));
});

test("a named zone requires the registered identifier and a matching profile", () => {
  const {row} = nowCase("");
  const path = "test/intl402/Temporal/Now/zonedDateTimeISO/timezone-string.js";
  const region = {...row,path};
  temporalMetadata(region,"temporalRegion");
  assert.throws(() => temporalMetadata(region,"temporalZone"));
  assert.throws(() => temporalMetadata({...region,flags:["onlyStrict"]},"temporalRegion"));
  assert.throws(() => temporalMetadata({...region,path:path.replace("intl402","built-ins")},"temporalRegion"));
  assert.throws(() => checkRegions(id => id));
});

test("zone observations read the returned slot after all calls",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const helpers = new Map([["sta.js",""],["assert.js",""]]);
  const sample = id => {
    const {row,source} = nowCase("Temporal.Now.zonedDateTimeISO("+JSON.stringify(id)+");");
    row.path = "test/intl402/Temporal/Now/zonedDateTimeISO/timezone-string.js";
    return {row,source,profile:"temporalRegion"};
  };
  assert.deepEqual(observeTemporal([sample("america/los_angeles")],helpers),
    {node:temporalNode,files:1,observations:2});
  assert.throws(() => observeTemporal([sample("America/Vancouver")],helpers));
});

test("clock enclosure checks the first failure and rejects out-of-range samples", () => {
  assert.equal(clockVerdict([0,1,1]),null);
  assert.equal(clockVerdict([0,1,0]),"seconds <= nowAfter");
  assert.equal(clockVerdict([-1,Number(-1n / 1000000n),-1]),"seconds <= nowAfter");
  assert.equal(clockVerdict([1,0,-1]),"seconds >= nowBefore");
  for (const invalid of [NaN,0.5,Infinity,-0,8640000000000001]) assert.throws(() => clockVerdict([0,invalid,1]));
});
