import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { moveProfile } from "./temporal-move.mjs";
import { civilYear } from "./temporal-merge.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

const row=(type,base="era-boundary-gregory")=>({
  path:"test/intl402/Temporal/"+type+"/from/"+base+".js",
  phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
  features:["Temporal","Intl.Era-monthcode"],includes:["temporalHelpers.js"],
  harness:["assert.js","sta.js","temporalHelpers.js"]
});
const profile="temporalFrom";

test("direct calendar construction distinguishes era pairs and leap months",()=>{
  for (const type of ["PlainDate","PlainYearMonth","PlainDateTime","ZonedDateTime"]) {
    for (const base of ["era-boundary-islamic-civil","era-boundary-ethiopic",
        "era-boundary-japanese","leap-months-hebrew"]) {
      const item=row(type,base);
      assert.equal(moveProfile(item.path),profile);
      temporalMetadata(item,profile);
      for (const patch of [{includes:[]},{features:["Temporal"]},{modes:["strict"]}])
        assert.throws(()=>temporalMetadata({...item,...patch},profile));
      assert.throws(()=>temporalMetadata(item,"temporalMoveDate"));
    }
    for (const base of ["era-boundary-hebrew","leap-months-ethiopic","era-boundary-roc-2"])
      assert.equal(moveProfile(row(type,base).path),undefined);
  }
  assert.equal(moveProfile(row("PlainMonthDay").path),undefined);
  assert.equal(civilYear("ethiopic",-5501).start,civilYear("ethioaa",-1).start);
  assert.equal(civilYear("ethiopic",-5500).start,civilYear("ethioaa",0).start);
  for (const year of [-10000,10000]) assert.ok(civilYear("ethiopic",year));
  for (const year of [-10001,10001]) assert.throws(()=>civilYear("ethiopic",year));
});

const helpers=new Map([["sta.js",""],["assert.js","var assert={};"],
  ["temporalHelpers.js","const TemporalHelpers={assertPlainDate(){},assertPlainYearMonth(){},assertPlainDateTime(){}};"]]);
function sample(type) {
  const ym=type==="PlainYearMonth",zoned=type==="ZonedDateTime";
  const clock=zoned || type==="PlainDateTime";
  const bag='era:"ce",eraYear:2023,monthCode:"M01",calendar'+(ym?"":",day:1")+
    (clock?",hour:12,minute:34":"")+(zoned?',timeZone:"UTC"':"");
  const ctor="Temporal."+type+".from({"+bag+"},options)";
  const helper="TemporalHelpers.assert"+(zoned?"PlainDateTime":type);
  const fields='2023,1,"M01"'+(ym?"":",1")+(clock?",12,34,0,0,0,0":"");
  return 'const calendar="gregory",options={overflow:"reject"};'+
    ["a","b","c","d"].map(n=>"const "+n+"="+ctor+";"+helper+"("+n+
      (zoned?".toPlainDateTime()":"")+","+fields+',"day","ce",2023);').join("");
}

test("direct assertions require the new object, the exact fields and shared options",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  for (const type of ["PlainDate","PlainYearMonth","PlainDateTime","ZonedDateTime"]) {
    const text=sample(type);
    const run=source=>observeTemporal([{source,profile,row:{...row(type),
      sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
    assert.deepEqual(run(text),{node:temporalNode,files:1,observations:2});
    for (const bad of [text.replace("(b","(a"),text.replace(',"ce",2023);',',"ce",2024);'),
        text.replace("},options);", '},{overflow:"reject"});'),
        text.replace('2023,1,"M01"','2023,2,"M02"'),
        text.slice(0,text.indexOf("const d="))]) {
      assert.notEqual(bad,text);
      assert.throws(()=>run(bad));
    }
  }
});
