import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { execFileSync } from "node:child_process";
import { isBoundary, isISOBoundary } from "./temporal-boundary.mjs";
import { civilYear, isMerge } from "./temporal-merge.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

test("ISO month boundaries keep the default calendar separate from explicit Intl cases", () => {
  const path = "test/built-ins/Temporal/PlainDate/prototype/add/month-boundary.js";
  const gregory = path.replace("built-ins","intl402").replace(".js","-gregory.js");
  assert.ok(isBoundary(path) && isISOBoundary(path));
  assert.ok(isBoundary(gregory) && !isISOBoundary(gregory));
  assert.ok(!isBoundary(path.replace("built-ins","intl402")));
  assert.ok(!isBoundary(gregory.replace("intl402","built-ins")));
  assert.ok(!isBoundary(path.replace("PlainDate","PlainYearMonth")));
  for (const year of [-1,0,99,1900,2000,2100]) {
    assert.deepEqual(civilYear("iso8601",year),civilYear("gregory",year));
  }
});

test("calendar years retain their era near the beginning of the common era", () => {
  const iso = y => new Date(86400000*civilYear("gregory",y).start).toISOString().split("T")[0];
  assert.deepEqual([-1,0,1,99,100].map(iso),
    ["-000001-01-01","0000-01-01","0001-01-01","0099-01-01","0100-01-01"]);
  assert.equal(civilYear("gregory",0).widths[1],29);
  assert.equal(civilYear("hebrew",5784).widths.length,13);
  assert.equal(civilYear("hebrew",5783).widths.length,12);
  for (const year of [1299,1601]) {
    assert.deepEqual(civilYear("islamic-umalqura",year),civilYear("islamic-civil",year));
  }
  assert.throws(() => civilYear("islamic-umalqura",10001));
  assert.throws(() => civilYear("persian",1502));
  for (const calendar of ["dangi","chinese"]) {
    assert.throws(() => civilYear(calendar,1898));
    const p = civilYear(calendar,1899);
    assert.deepEqual(p.widths,[30,29,30,30,29,30,29,30,29,30,29,30]);
    assert.equal(p.after,0);
    assert.equal(p.start,Date.UTC(1899,1,10)/86400000);
    assert.equal(p.widths.reduce((x,y) => x+y,p.start),civilYear(calendar,1900).start);
  }
  assert.throws(() => civilYear("chinese",2101));
});

test("two endpoints in every ICU4X month agree with the separate native runtime",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const url = new URL("./temporal-merge.mjs",import.meta.url).href;
  const body = 'import { checkCivilTables } from '+JSON.stringify(url)+'; checkCivilTables(true);';
  execFileSync(process.env.TEST262_TEMPORAL_NODE,["--input-type=module","--eval",body],
    {timeout:30000,encoding:"utf8"});
});

const path = "test/intl402/Temporal/PlainDate/prototype/with/mutually-exclusive-fields-gregory.js";
const row = { path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
  includes:["temporalHelpers.js"],harness:["assert.js","sta.js","temporalHelpers.js"],
  features:["Temporal","Intl.Era-monthcode"] };

test("only supported calendars and methods use the merge proof", () => {
  assert.ok(isMerge(path));
  temporalMetadata(row,"temporalMerge");
  assert.ok(!isMerge(path.replace("gregory","unknown")));
  assert.ok(!isMerge(path.replace("/with/","/add/")));
  assert.throws(() => temporalMetadata({...row,features:["Temporal"]},"temporalMerge"));
  assert.throws(() => temporalMetadata({...row,includes:[]},"temporalMerge"));
});

test("the observer requires fresh changes, the original receiver and two TypeErrors",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const helpers = new Map([["sta.js",""],["assert.js",""],
    ["temporalHelpers.js","const TemporalHelpers = { assertPlainDate(d) { if (!(d instanceof Temporal.PlainDate)) throw 1; } };"]]);
  const source = `const options={overflow:"reject"};
    const instance=Temporal.PlainDate.from({year:0,month:7,day:2,calendar:"gregory"},options);
    const show=TemporalHelpers.assertPlainDate;
    show(instance);
    show(instance.with({era:"bce",eraYear:2},options));
    show(instance.with({year:10},options));
    show(instance.with({month:3},options));
    show(instance.with({monthCode:"M02"},options));
    for (const bag of [{eraYear:2},{era:"ce"}]) {
      try { instance.with(bag); throw 1; } catch (e) { if (!(e instanceof TypeError)) throw e; }
    }`;
  const run = source => observeTemporal([{row:{...row,sha256:createHash("sha256").update(source).digest("hex")},
    source,profile:"temporalMerge"}],helpers);
  assert.deepEqual(run(source),{node:temporalNode,files:1,observations:2});
  assert.throws(() => run(source.replace("show(instance);","")));
  assert.throws(() => run(source.replace("{year:10},options","{year:10},{...options}")));
});
