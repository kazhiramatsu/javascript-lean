import test from "node:test";
import assert from "node:assert/strict";
import { coverage } from "./coverage.mjs";
import { emptySharedPath, emptySharedMessage, observeEmptyShared, validateEmptyShared } from "./buffer-slice-difference.mjs";
import divergence from "./divergences.json" with { type:"json" };
import targets from "./targets.json" with { type:"json" };

const profile="bufferSlice";
const row={path:emptySharedPath,sha256:"cfbb8c1766ee7b87a53e5b9d072d540d591d874fe7d5e614409519f3169c4dbc",
  phase:"positive",type:null,flags:[],features:["SharedArrayBuffer"],modes:["sloppy","strict"],
  harness:["assert.js","sta.js"],includes:[]};
const proof={profile,path:row.path,modes:row.modes,sha256:row.sha256};

test("an empty shared slice remains a kernel result without earning a match",()=>{
  const groups=divergence.groups.filter(g=>g.files.includes(emptySharedPath));
  assert.deepEqual(groups,[{profile,phase:"positive",expected:null,observed:"TypeError",
    message:emptySharedMessage,files:[emptySharedPath]}]);
  assert.ok(!Object.values(targets).flat().includes(row.path));
  const inventory={files:new Map([[row.path,row]]),helpers:2,fixtures:0};
  assert.throws(()=>coverage(inventory,[proof]),/unexpected empty shared slice credit/);
  const {summary}=coverage(inventory,[],[proof]);
  assert.equal(summary.totals.proved,0);
  assert.equal(summary.kernel.files,1);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
});

test("reclassification requires the exact source, modes and shared buffer receiver",()=>{
  validateEmptyShared(row,profile);
  for (const patch of [{path:row.path.replace("Shared","")},{sha256:"00"},{flags:["onlyStrict"]},
      {features:[]},{modes:["sloppy"]},{harness:[]},{includes:["testTypedArray.js"]}]) {
    assert.throws(()=>validateEmptyShared({...row,...patch},profile));
  }
  assert.throws(()=>observeEmptyShared({row,profile,source:"throw new TypeError();"},new Map()));
});
