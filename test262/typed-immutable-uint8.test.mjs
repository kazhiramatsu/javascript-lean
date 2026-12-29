import test from "node:test";
import assert from "node:assert/strict";
import { coverage } from "./coverage.mjs";
import { differences } from "./publish.mjs";
import { observeImmutable } from "./immutable-runtime.mjs";
import { typedImmutableUint8Metadata, observeTypedImmutableUint8 } from "./typed-immutable-uint8.mjs";
import divergence from "./divergences.json" with { type:"json" };
import targets from "./targets.json" with { type:"json" };

const profile="typedImmutableUint8";
const sources=[
  ["test/built-ins/Uint8Array/prototype/setFromBase64/throws-when-target-is-backed-by-immutable-arraybuffer.js",
    "fee923a3c18559334074de13d909df5121a3231fbc5590a73295679a21924b4c"],
  ["test/built-ins/Uint8Array/prototype/setFromHex/throws-when-target-is-backed-by-immutable-arraybuffer.js",
    "073d49425690beff81d18ed6e2048453fe5242bd0eed3f76d8672a9fbec9d756"],
];
const includes=["testTypedArray.js","compareArray.js"];
const files=new Map(sources.map(([path,sha256])=>[path,{
  path,sha256,flags:[],phase:"positive",type:null,modes:["sloppy","strict"],
  features:["TypedArray","uint8array-base64","immutable-arraybuffer"],
  includes,harness:["assert.js","sta.js",...includes],
}]));
const inventory={files,helpers:4,fixtures:0};
const proofs=Array.from(files.values(),({path,sha256,modes})=>({profile,path,sha256,modes}));

test("immutable byte writes earn only separate kernel results",()=>{
  assert.deepEqual(divergence.groups.filter(g=>g.profile===profile),[
    {profile,phase:"positive",expected:null,observed:"Test262Error",files:[...files.keys()]},
  ]);
  assert.ok(!Object.values(targets).flat().some(p=>files.has(p)));
  assert.throws(()=>coverage(inventory,proofs),/unexpected immutable byte write credit/);
  const {summary,rows}=coverage(inventory,[],proofs);
  assert.equal(summary.totals.proved,0);
  assert.equal(summary.immutable.files,0);
  assert.equal(summary.kernel.files,2);
  assert.deepEqual(summary.divergences,{files:2,variants:4});
  const report=differences(summary,rows);
  assert.equal(report.split("102, 111, 111, 4").length-1,2);
  for (const path of files.keys()) assert.equal(report.split(path).length-1,1);
});

test("immutable byte writes reject a different source, mode, helper, or runtime route",()=>{
  for(const row of files.values()){
    typedImmutableUint8Metadata(row,profile);
    for(const patch of [{sha256:"00"},{features:[]},{flags:["onlyStrict"]},{modes:["strict"]},
      {includes:[]},{harness:[]},{path:row.path.replace(".js","-other.js")}]){
      assert.throws(()=>typedImmutableUint8Metadata({...row,...patch},profile));
    }
    assert.throws(()=>typedImmutableUint8Metadata(row,"typedImmutableBufferConversions"));
    const c={row,profile,source:"throw new TypeError();"};
    assert.throws(()=>observeTypedImmutableUint8(c,new Map()));
    assert.throws(()=>observeImmutable([c],new Map()),/must reproduce the disagreement/);
  }
});
