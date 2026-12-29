import test from "node:test";
import assert from "node:assert/strict";
import { coverage } from "./coverage.mjs";
import { uint8LimitPaths, uint8LimitMessage, observeUint8LimitDifference, validateUint8LimitDifference } from "./uint8-limit-difference.mjs";
import divergence from "./divergences.json" with { type:"json" };
import targets from "./targets.json" with { type:"json" };

const [uint8LimitPath]=uint8LimitPaths;
const profile="uint8Limit";
const row={path:uint8LimitPath,sha256:"a71b45ce1744bcc73f624aee88c8a5ca4b2948cb0dabc71c1286b0ab5bbf219e",
  phase:"positive",type:null,flags:[],features:["uint8array-base64","TypedArray"],modes:["sloppy","strict"],
  harness:["assert.js","sta.js"],includes:[]};
const proof={profile,path:row.path,modes:row.modes,sha256:row.sha256};

test("a full Base64 destination remains a kernel result without earning a match",()=>{
  const groups=divergence.groups.filter(g=>g.files.includes(uint8LimitPath));
  assert.deepEqual(groups,[{profile,phase:"positive",expected:null,observed:"SyntaxError",
    message:uint8LimitMessage,files:[uint8LimitPath]}]);
  assert.ok(!Object.values(targets).flat().includes(row.path));
  const inventory={files:new Map([[row.path,row]]),helpers:2,fixtures:0};
  assert.throws(()=>coverage(inventory,[proof]),/unexpected Base64 capacity credit/);
  const {summary}=coverage(inventory,[],[proof]);
  assert.equal(summary.totals.proved,0);
  assert.equal(summary.kernel.files,1);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
});

test("reclassification requires the exact source, modes and Base64 input",()=>{
  validateUint8LimitDifference(row,profile);
  for (const patch of [{path:row.path.replace(".js","-empty.js")},{sha256:"00"},{flags:["onlyStrict"]},
      {features:[]},{modes:["sloppy"]},{harness:[]},{includes:["testTypedArray.js"]}]) {
    assert.throws(()=>validateUint8LimitDifference({...row,...patch},profile));
  }
  assert.throws(()=>observeUint8LimitDifference({row,profile,source:"throw new SyntaxError();"},new Map()));
});
