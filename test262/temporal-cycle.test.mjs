import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { validateYear } from "./temporal-merge.mjs";
import { cycleProfile } from "./temporal-cycle.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

const profile="temporalCycle";
function row(file,property="monthsInYear",family="ZonedDateTime") {
  return {path:"test/intl402/Temporal/"+family+"/prototype/"+property+"/"+file+".js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],includes:[],
    features:file.startsWith("basic-")?["Temporal","Intl.Era-monthcode"]:["Temporal"],
    harness:["assert.js","sta.js"]};
}

test("year membership loops pin the getter and feature set",()=>{
  for (const x of [row("basic-chinese"),row("dangi-calendar-dates","inLeapYear"),
      row("basic-hebrew"),row("chinese-calendar-leap-days"),row("basic-islamic-umalqura","daysInYear")]) {
    assert.equal(cycleProfile(x.path),profile);
    temporalMetadata(x,profile);
    assert.throws(()=>temporalMetadata(x,"temporalYear"));
    for (const patch of [{features:[]},{flags:["onlyStrict"]},{harness:[]},{modes:["strict"]}])
      assert.throws(()=>temporalMetadata({...x,...patch},profile));
  }
  for (const x of [row("chinese-calendar-dates"),row("basic-chinese","daysInYear"),
      row("basic-hebrew","monthsInYear","PlainMonthDay"),row("basic-islamic-civil")])
    assert.equal(cycleProfile(x.path),undefined);
});

const helpers=new Map([["sta.js",""],["assert.js","var assert={sameValue(){}};"]]);
test("calendar loops require a getter on the actual instance and a search of the original list",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const x=row("chinese-calendar-leap-days");
  const a=`const calendar="chinese";const leapYears=[2023];
    for (var year=2022; year<2024; year++) {
      const date=Temporal.ZonedDateTime.from({year,month:1,day:1,timeZone:"UTC",calendar});
      assert.sameValue(date.monthsInYear,leapYears.includes(year)?13:12);
    }`;
  const run=(source,item=x)=>observeTemporal([{row:{...item,
    sha256:createHash("sha256").update(source).digest("hex")},source,profile}],helpers);
  for (const [source,item] of [[a,x],[a.replace("day:1","day:1,hour:12,minute:34"),row("basic-chinese")]]) {
    assert.deepEqual(run(source,item),{node:temporalNode,files:1,observations:2});
  }
  for (const bad of [a.replace("date.monthsInYear","year===2023?13:12"),
      a.replace("leapYears.includes","[2023].includes"),a.replace("year,month","year:2022,month"),
      a.replace("day:1","day:1,hour:1"),a.replace("13:12","12:13"),a.replace("includes(year)","includes(year,0)")])
    assert.throws(()=>run(bad));
});

test("table-driven month widths use the actual number of iterations",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const item=row("basic-chinese","daysInMonth","PlainYearMonth");
  const profile="temporalSpan";
  const source=`const calendar="chinese",options={overflow:"reject"};
    const sampleYears={1971:[29,30,0],1972:[29,30,0]};
    for (var [year,daysInMonth] of Object.entries(sampleYears)) {
      for (var month=1; month<daysInMonth.length; month++) {
        const date=Temporal.PlainYearMonth.from({year,month,calendar});
        assert.sameValue(date.daysInMonth,daysInMonth[month-1],\`\${date}\`);
      }
    }`;
  const run=source=>observeTemporal([{row:{...item,
    sha256:createHash("sha256").update(source).digest("hex")},source,profile}],helpers);
  assert.deepEqual(run(source),{node:temporalNode,files:1,observations:2});
  for (const bad of [source.replace("[29,30,0]","[29,29,0]"),source.replace("month-1","month"),
      source.replace("${date}","${date.year}"),source.replace("daysInMonth.length","4")])
    assert.throws(()=>run(bad));
});

test("six month rows use the last array and each individual loop bound",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const item=row("basic-hebrew","daysInMonth","PlainDate");
  const profile="temporalSpan";
  const source=`const calendar="hebrew";const options={overflow:"reject"};
    const sampleYears={5730:[30,0],5732:[30,30,0],5778:[30,0],
      5779:[30,30,0],5781:[30,0],5782:[30,29,0]};
    for (var [year,daysInMonth] of Object.entries(sampleYears)) {
      for (var month=1; month<daysInMonth.length; month++) {
        const date=Temporal.PlainDate.from({year,month,day:1,calendar});
        assert.sameValue(date.daysInMonth,daysInMonth[month-1],\`\${date}\`);
      }
    }`;
  const run=source=>observeTemporal([{row:{...item,
    sha256:createHash("sha256").update(source).digest("hex")},source,profile}],helpers);
  assert.deepEqual(run(source),{node:temporalNode,files:1,observations:2});
  for (const bad of [source.replace("5778:[30,0],",""),source.replace("5782:[30,29","5782:[30,30"),
      source+";daysInMonth=sampleYears[5778];",source+";year=5782;"])
    assert.throws(()=>run(bad));
});

test("calendar tables bind string keys and include only the specified message",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const item=row("basic-hebrew","daysInYear","PlainDate");
  const profile="temporalYearTable";
  temporalMetadata(item,profile);
  assert.throws(()=>temporalMetadata(item,"temporalCycle"));
  for (const patch of [{features:[]},{modes:["sloppy"]},{harness:[]},
      {path:item.path.replace("hebrew","islamic-umalqura")}])
    assert.throws(()=>temporalMetadata({...item,...patch},profile));
  const values=Array.from({length:80},(_,i)=>{
    const year=5730+i;
    const days=validateYear("hebrew",year).widths.reduce((a,b)=>a+b,0);
    return year+":"+days;
  });
  const source=`const calendar="hebrew";const options={overflow:"reject"};
    const sampleData={${values.join(",")}}
    for (var [year,days] of Object.entries(sampleData)) {
      const date=Temporal.PlainDate.from({year,month:1,calendar,day:1});
      assert.sameValue(date.daysInYear,days,"days in year "+year);
    }`;
  const run=source=>observeTemporal([{row:{...item,
    sha256:createHash("sha256").update(source).digest("hex")},source,profile}],helpers);
  assert.deepEqual(run(source),{node:temporalNode,files:1,observations:2});
  for (const bad of [source.replace("year,month","year:Number(year),month"),
      source.replace("days in year ","year "),source.replace("date.daysInYear","days"),
      source.replace(values[7]+",",""),source+";year=5809;",source+";days=0;"])
    assert.throws(()=>run(bad));
});
