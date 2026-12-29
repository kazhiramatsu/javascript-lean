import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { aliasSite } from "./temporal-alias.mjs";
import { observeTemporal, temporalMetadata } from "./temporal.mjs";

const profile = "temporalAlias";
const row = {
  path:"test/intl402/Temporal/PlainDate/from/canonicalize-calendar.js",
  phase:"positive", type:null, flags:[], modes:["sloppy","strict"], includes:[],
  features:["Temporal","Intl.Era-monthcode"], harness:["assert.js","sta.js"],
};

test("calendar alias routes distinguish constructors, methods and helper-free inputs",()=>{
  temporalMetadata(row,profile);
  const path = row.path.replace("PlainDate/from","PlainMonthDay");
  temporalMetadata({...row,path,features:["Temporal"]},profile);
  assert.deepEqual(aliasSite(path),{family:"PlainMonthDay",operation:"constructor"});
  for(const patch of [{flags:["onlyStrict"]},{modes:["strict"]},{features:["Temporal"]},
      {includes:["temporalHelpers.js"]},{path:row.path.replace("/from/","/prototype/from/")},
      {path:path.replace("/canonicalize","/prototype/until/canonicalize")}]){
    assert.throws(()=>temporalMetadata({...row,...patch},profile));
  }
});

test("a correct ID alone cannot mask an incorrect date or an unused input",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const harness = new Map([["sta.js",""],["assert.js","var assert = {sameValue(){}};"]]);
  const source = "[\"2024-06-09[u-ca=islamicc]\",{year:1445,month:12,day:2,calendar:\"islamicc\"},].forEach((arg)=>{const result=Temporal.PlainDate.from(arg);assert.sameValue(result.calendarId,\"islamic-civil\");});";
  const run = text => observeTemporal([{row:{...row,
    sha256:createHash("sha256").update(text).digest("hex")},source:text,profile}],harness);
  assert.equal(run(source).observations,2);
  for(const altered of [source.replace("day:2","day:4"),
      source.replace("result.calendarId",'"islamic-civil"'),
      source.replace(".from(arg)",'.from("2024-06-09[u-ca=islamicc]")'),
      source.replace("forEach","map")]) assert.throws(()=>run(altered));
});
