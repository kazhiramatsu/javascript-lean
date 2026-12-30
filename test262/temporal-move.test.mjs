import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { civilYear } from "./temporal-merge.mjs";
import { moveProfile, destination } from "./temporal-move.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

const path="test/intl402/Temporal/PlainDate/prototype/add/basic-gregory.js";
const row={path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
  features:["Temporal","Intl.Era-monthcode"],includes:["temporalHelpers.js"],
  harness:["assert.js","sta.js","temporalHelpers.js"]};
const profile="temporalMoveDate";
test("ISO arithmetic uses bare input records and needs no Intl fields",()=>{
  const file = "test/built-ins/Temporal/PlainDate/prototype/subtract/basic-arithmetic.js";
  for (const family of ["PlainDate","PlainDateTime","ZonedDateTime"]) {
    const p = file.replace("PlainDate",family);
    assert.equal(moveProfile(p),"temporalMoveISO");
    temporalMetadata({...row,path:p,features:["Temporal"]},"temporalMoveISO");
    assert.throws(()=>temporalMetadata({...row,path:p},"temporalMoveISO"));
  }
  assert.equal(moveProfile(file.replace("PlainDate","PlainYearMonth")),undefined);
  assert.equal(moveProfile(file.replace("built-ins","intl402")),undefined);
});

test("calendar shift admission distinguishes families and loop syntax",()=>{
  temporalMetadata(row,profile);
  assert.equal(moveProfile(path),profile);
  assert.equal(moveProfile(path.replace("PlainDate","PlainYearMonth")),"temporalMoveMonth");
  assert.equal(moveProfile(path.replace("add/","subtract/")),profile);
  for (const calendar of ["indian","islamic-umalqura"]) {
    const loop=path.replace("basic-gregory","constrain-day-"+calendar);
    assert.equal(moveProfile(loop),"temporalRows");
    assert.equal(moveProfile(loop.replace("PlainDate","PlainYearMonth")),undefined);
    temporalMetadata({...row,path:loop},"temporalRows");
    assert.throws(()=>temporalMetadata({...row,path:loop},profile));
    assert.throws(()=>temporalMetadata({...row,path:loop,includes:[]},"temporalRows"));
  }
  for (const name of ["basic-unknown","month-boundary-gregory",
      "leap-month-hebrew-numerical-months"]) {
    assert.equal(moveProfile(path.replace("basic-gregory",name)),undefined);
  }
  assert.throws(()=>temporalMetadata(row,"temporalMoveMonth"));
  assert.throws(()=>temporalMetadata({...row,features:["Temporal"]},profile));
});

test("balance months before clamping and applying weeks and days",()=>{
  const start={year:2024,monthCode:"M01",day:31};
  const shift=(d,reject=false)=>destination("gregory",start,d,reject,civilYear);
  const epoch=(m,d)=>Date.UTC(2024,m-1,d)/86400000;
  assert.equal(shift([0,1,0,0]),epoch(2,29));
  assert.equal(shift([0,1,0,0],true),undefined);
  assert.equal(shift([0,1,1,1]),epoch(3,8));
  assert.equal(shift([0,-1,0,-1]),epoch(0,30));
  const adar={year:5784,monthCode:"M05L",day:1};
  assert.equal(destination("hebrew",adar,[1,0,0,0],true,civilYear),undefined);
  const y=civilYear("hebrew",5785);
  assert.equal(destination("hebrew",adar,[1,0,0,0],false,civilYear),
    y.start+y.widths.slice(0,5).reduce((a,b)=>a+b,0));
});

test("fresh return values, original options and caught errors are all required",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const helpers=new Map([["sta.js",""],["assert.js",
    "var assert={throws(C,fn){try{fn()}catch(e){if(e instanceof C)return;throw e}throw 1}};"],
    ["temporalHelpers.js","const TemporalHelpers={assertPlainDate(d){if(!(d instanceof Temporal.PlainDate))throw 1}};"]]);
  const body=`const calendar="gregory";
    const options={overflow:"reject"};
    const a=Temporal.PlainDate.from({calendar,year:2024,month:1,day:31},options);
    const d=new Temporal.Duration(0,1);
    const result=a.add(d);
    TemporalHelpers.assertPlainDate(result);
    assert.throws(RangeError,()=>a.add(d,options));`;
  const run=source=>observeTemporal([{profile,source,row:{...row,
    sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
  assert.deepEqual(run(body),{node:temporalNode,files:1,observations:2});
  const clipped=body.replace("month:1,day:31},options","month:2,day:31}")
    .replace("assert.throws(RangeError,()=>a.add(d,options));",
      "if(a.day!==29||result.month!==3||result.day!==29)throw 1;");
  assert.deepEqual(run(clipped),{node:temporalNode,files:1,observations:2});
  assert.throws(()=>run(clipped.replace("day:31}","day:31},options")));
  assert.throws(()=>run(body.replace("assertPlainDate(result)","assertPlainDate(a)")));
  assert.throws(()=>run(body.replace("a.add(d,options)","a.add(d,{...options})")));
  assert.throws(()=>run(body.replace("()=>a.add(d,options)","()=>{throw new RangeError()}")));
});
