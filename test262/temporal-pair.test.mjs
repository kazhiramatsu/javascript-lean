import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { distanceProfile } from "./temporal-distance.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

function sample(family,basename="era-boundary-gregory",method="until") {
  return {path:"test/intl402/Temporal/"+family+"/prototype/"+method+"/"+basename+".js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    features:["Temporal","Intl.Era-monthcode"],includes:["temporalHelpers.js"],
    harness:["assert.js","sta.js","temporalHelpers.js"]};
}

test("paired comparisons require the selected calendar, family and helper",()=>{
  for (const [family,tag] of [["PlainDate","Date"],["PlainDateTime","Time"],
      ["PlainYearMonth","Month"],["ZonedDateTime","Zoned"]]) {
    const profile="temporalPair"+tag;
    for (const method of ["since","until"]) for (const base of ["era-boundary-japanese",
        "era-boundary-islamic-umalqura","leap-months-dangi","leap-months-hebrew"]) {
      const row=sample(family,base,method);
      assert.equal(distanceProfile(row.path),profile);
      temporalMetadata(row,profile);
      assert.throws(()=>temporalMetadata({...row,features:["Temporal"]},profile));
      assert.throws(()=>temporalMetadata({...row,includes:[]},profile));
      assert.throws(()=>temporalMetadata(row,"temporalMatrix"+tag));
    }
    for (const base of ["era-boundary-hebrew","leap-months-japanese","leap-months-dangi-old"]) {
      assert.equal(distanceProfile(sample(family,base).path),undefined);
    }
  }
});

const helpers=new Map([["sta.js",""],["assert.js","var assert={};"],
  ["temporalHelpers.js",`const TemporalHelpers={
    assertDuration(){},
    assertDurationsEqual(a,b,s) {
      this.assertDuration(a,b.years,b.months,b.weeks,b.days,b.hours,b.minutes,b.seconds,
        b.milliseconds,b.microseconds,b.nanoseconds,s);
    }
  };`]]);
const synthetic=(family)=>{
  const ym=family==="PlainYearMonth",zoned=family==="ZonedDateTime";
  const extra=ym?"":", day: 1"+(family==="PlainDate"?"":", hour: 12, minute: 34")+
    (zoned?', timeZone: "UTC"':"");
  const a='Temporal.'+family+'.from({calendar, year:2024, month:1'+extra+'},options)';
  const b=a.replace("month:1","month:2");
  const label="2024-M01-1 : 2024-M02-1 largestUnit ";
  const fields=ym?'0,1':'0,1,0,0';
  const prefix=`const calendar="gregory", options={overflow:"reject"};
    const x=${a}, y=${b}, tests=[[x,y,[${fields},"y"],[${fields},"m"]]];
    const d=x.until(y,{largestUnit:"years"});
    TemporalHelpers.assertDuration(d,0,1,0,0,0,0,0,0,0,0,"y");
    const e=x.until(y,{largestUnit:"months"});
    TemporalHelpers.assertDuration(e,0,1,0,0,0,0,0,0,0,0,"m");`;
  if (ym) return prefix;
  return prefix+`
    const a=x.withCalendar("iso8601"), b=y.withCalendar("iso8601");
    const weeks=x.until(y,{largestUnit:"weeks"});
    const other=a.until(b,{largestUnit:"weeks"});
    TemporalHelpers.assertDurationsEqual(weeks,other,"${label}weeks");
    TemporalHelpers.assertDurationsEqual(x.until(y),a.until(b),"${label}days");`;
};

test("pair observers compare ISO objects, omitted options and nested duration assertions",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  for (const family of ["PlainDate","PlainDateTime","ZonedDateTime","PlainYearMonth"]) {
    const example=sample(family), source=synthetic(family);
    const run=text=>observeTemporal([{source:text,profile:distanceProfile(example.path),row:{
      ...example,sha256:createHash("sha256").update(text).digest("hex")}}],helpers);
    assert.deepEqual(run(source),{node:temporalNode,files:1,observations:2});
    assert.throws(()=>run(source.replace('0,"m");','0,"x");')));
    if (family==="PlainYearMonth") continue;
    for (const wrong of [source.replace("a.until(b)","x.until(y)"),
        source.replace("x.until(y),a","x.until(y,{}),a"),source.replace("other,","weeks,"),
        source.replace("largestUnit days","largestUnit hours")]) assert.throws(()=>run(wrong));
  }
});
