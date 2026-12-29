import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { distanceProfile } from "./temporal-distance.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

const path="test/intl402/Temporal/PlainDate/prototype/until/proleptic-gregory.js";
const row={path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
  features:["Temporal","Intl.Era-monthcode"],includes:["temporalHelpers.js"],
  harness:["assert.js","sta.js","temporalHelpers.js"]};
const profile="temporalDistance";

test("calendar differences require the exact operation, family, calendar and helper",()=>{
  for (const family of ["PlainDate","PlainDateTime","ZonedDateTime"]) {
    for (const method of ["since","until"]) for (const system of ["gregory","buddhist","japanese","roc"]) {
      const p=path.replace("PlainDate",family).replace("until",method).replace("gregory",system);
      assert.equal(distanceProfile(p),profile);
      temporalMetadata({...row,path:p},profile);
    }
  }
  for (const p of [path+"x",path.replace("until","add"),path.replace("PlainDate","PlainYearMonth"),
      path.replace("gregory","chinese"),path.replace("proleptic","month-boundary")]) {
    assert.equal(distanceProfile(p),undefined);
    assert.throws(()=>temporalMetadata({...row,path:p},profile));
  }
  assert.throws(()=>temporalMetadata({...row,features:["Temporal"]},profile));
  assert.throws(()=>temporalMetadata({...row,includes:[]},profile));
});

test("calendar differences recover the other operand and reach the exact helper call",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const helpers=new Map([["sta.js",""],["assert.js","var assert={};"],
    ["temporalHelpers.js","const TemporalHelpers={assertDuration(){}};"]]);
  const body=`const calendar="gregory";
    const a=Temporal.PlainDate.from({calendar,year:2024,month:1,day:31});
    const b=Temporal.PlainDate.from({calendar,year:2024,month:3,day:30});
    const d=a.until(b,{largestUnit:"months"});
    TemporalHelpers.assertDuration(d,0,1,0,30,0,0,0,0,0,0,"interval");`;
  const run=(source,op="until")=>observeTemporal([{profile,source,row:{...row,
    path:path.replace("until",op),sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
  const report={node:temporalNode,files:1,observations:2};
  assert.deepEqual(run(body),report);
  assert.deepEqual(run(body.replace("a.until(b","b.since(a").replace(",30,",",29,"),"since"),report);
  for (const change of [body.replace(",30,",",29,"),body.replace(",30,0",",30,-0"),
      body.replace("Duration(d,","Duration(new Temporal.Duration(0,1,0,30),"),
      body.replace("months\"","months\",roundingMode:\"trunc\""),
      body.split("TemporalHelpers.")[0]]) assert.throws(()=>run(change));
});

test("table profiles distinguish leap years, extra months and the year-month arity",()=>{
  for (const [family,kind] of [["PlainDate","Date"],["PlainDateTime","Time"],
      ["ZonedDateTime","Zoned"],["PlainYearMonth","Month"]]) {
    const p=path.replace("PlainDate",family).replace("proleptic","basic");
    assert.equal(distanceProfile(p),"temporalMatrix"+kind);
    assert.equal(distanceProfile(p.replace("basic","wrapping-at-end-of-month")),
      kind==="Month"?undefined:"temporalWrap");
    assert.equal(distanceProfile(p.replace("basic-gregory","intercalary-month-coptic")),"temporalMatrix"+kind);
    assert.equal(distanceProfile(p.replace("basic","leap-year")),kind==="Month"?undefined:"temporalMatrix"+kind);
    assert.equal(distanceProfile(p.replace("basic","intercalary-month")),undefined);
    assert.throws(()=>temporalMetadata({...row,path:p},profile));
  }
});

test("each nested date call must use the original row and reach its own assertion",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const helpers=new Map([["sta.js",""],["assert.js","var assert={};"],
    ["temporalHelpers.js","const TemporalHelpers={assertDuration(){}};"]]);
  const body="const calendar = \"gregory\";\nconst small = Temporal.PlainDate.from({ year: 2024, monthCode: \"M01\", day: 31, calendar })\nconst big = Temporal.PlainDate.from({ year: 2024, month: 3, day: 30, calendar });\nconst tests = [\n  [\n    small, big, \"case 0\",\n    [\"years\", 0, 1, 0, 30],\n    [\"months\", 0, 1, 0, 30],\n    [\"weeks\", 0, 0, 8, 3],\n    [\"days\", 0, 0, 0, 59],\n  ]\n];\nfor (const [one, two, descr, ...units] of tests) {\n  for (const [largestUnit, years, months, weeks, days] of units) {\n    TemporalHelpers.assertDuration(one.until(two, { largestUnit }),\n      years, months, weeks, days, 0, 0, 0, 0, 0, 0, descr);\n  }\n}\n";
  const run=source=>observeTemporal([{profile:"temporalMatrixDate",source,row:{...row,
    path:path.replace("proleptic","basic"),sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
  assert.deepEqual(run(body),{node:temporalNode,files:1,observations:2});
  const clamped=body.replace("month: 3, day: 30","month: 2, day: 30")
    .replaceAll("0, 1, 0, 30","0, 0, 0, 29")
    .replace("0, 0, 8, 3","0, 0, 4, 1").replace("0, 0, 0, 59","0, 0, 0, 29");
  assert.deepEqual(run(clamped),{node:temporalNode,files:1,observations:2});
  assert.throws(()=>run(clamped.replace("day: 30, calendar }","day: 30, calendar }, {overflow:'reject'}")));
  assert.throws(()=>run(body.replace("of units","of units.slice(1)")));
  assert.throws(()=>run(body.replace("0, descr);",'0, "changed");')));
  assert.throws(()=>run(body.replace("one.until(two","two.until(one")));
});


test("month-end loops reuse the end date and create a new receiver for each unit",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const helpers=new Map([["sta.js",""],["assert.js","var assert={};"],
    ["temporalHelpers.js","const TemporalHelpers={assertDuration(){}};"]]);
  const body="const calendar = \"gregory\";\nconst options = { overflow: \"reject\" };\n// synthetic 0\n{\n const end = Temporal.PlainDate.from({ year: 2024, month: 2, day: 29, calendar }, options);\n for (const largestUnit of [\"years\", \"months\"]) {\n   TemporalHelpers.assertDuration(Temporal.PlainDate.from({ year: 2024, month: 1, day: 30, calendar }).until(end, { largestUnit }), 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, `clipped (${largestUnit})`);\n }\n}\n{\nconst end = Temporal.PlainDate.from({ year: 2024, month: 3, day: 1, calendar }, options);\nconst start = Temporal.PlainDate.from({ year: 2024, month: 2, day: 29, calendar }, options);\nTemporalHelpers.assertDuration(start.until(end, { largestUnit: \"days\" }), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, \"fixed\");\n}\n";
  const run=source=>observeTemporal([{profile:"temporalWrap",source,row:{...row,
    path:path.replace("proleptic","wrapping-at-end-of-month"),
    sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
  assert.deepEqual(run(body),{node:temporalNode,files:1,observations:2});
  assert.throws(()=>run(body.replace('["years", "months"]','["months", "years"]')));
  assert.throws(()=>run(body.replace('${largestUnit}',"years")));
  assert.throws(()=>run(body.replace("until(end,", "until(Temporal.PlainDate.from({year:2024,month:2,day:29,calendar}, options),")));
});
