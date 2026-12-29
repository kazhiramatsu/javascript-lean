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
