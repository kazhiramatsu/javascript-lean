import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { isOrdinal } from "./temporal-ordinal.mjs";
import { observeTemporal, temporalMetadata, temporalNode } from "./temporal.mjs";

const path="test/intl402/Temporal/PlainDateTime/prototype/add/leap-month-chinese-numerical-months.js";
const row={path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["Temporal"],
  includes:[],harness:["assert.js","sta.js"]};
const profile="temporalOrdinal";

test("only numeric leap-month inputs use the ordinal rejection proof",()=>{
  temporalMetadata(row,profile);
  assert.ok(isOrdinal(path.replace("PlainDateTime","ZonedDateTime").replace("add/","subtract/")));
  for (const name of ["gregory","iso8601","japanese"]) {
    assert.throws(()=>temporalMetadata({...row,path:path.replace("chinese",name)},profile));
  }
  for (const patch of [{modes:["strict"]},{features:["Temporal","Intl.Era-monthcode"]},
      {flags:["module"]},{harness:[]},{includes:["temporalHelpers.js"]}]) {
    assert.throws(()=>temporalMetadata({...row,...patch},profile));
  }
});

test("both failures must come from the receiver and read fresh options in order",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const helpers=new Map([["sta.js",""],["assert.js",
    "var assert={throws(C,fn){try{fn()}catch(e){if(e instanceof C)return;throw e}throw 1}};"]]);
  const body=`const instance=Temporal.PlainDateTime.from({calendar:'chinese',year:2023,month:3,day:1});
    const opt={overflow:'reject'};
    assert.throws(RangeError,()=>instance.add('P1Y2M',opt));
    const oneYear=new Temporal.Duration(1);
    assert.throws(RangeError,()=>instance.add(oneYear,{overflow:'reject'}));`;
  const run=source=>observeTemporal([{profile,source,row:{...row,
    sha256:createHash("sha256").update(source).digest("hex")}}],helpers);
  assert.deepEqual(run(body),{node:temporalNode,files:1,observations:2});
  assert.throws(()=>run(body.replace("oneYear,{overflow:'reject'}","oneYear,opt")));
  assert.throws(()=>run(body.replace("'P1Y2M'","'P1Y2M3D'")));
  assert.throws(()=>run(body.replace("instance.add('P1Y2M',opt)","{throw new RangeError()}")));
  assert.throws(()=>run(body.replace("instance.add('P1Y2M',opt)",
    "{try{instance.add('P1Y2M',opt)}catch{throw new RangeError()}}")));
});
