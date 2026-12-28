import assert from "node:assert/strict";
import test from "node:test";
import { concatMetadata, concatProfile } from "./iterator-concat.mjs";
import { observeConcat, observeTemporal, observeUpsert, temporalNode } from "./temporal.mjs";
import { coverage } from "./coverage.mjs";
import { sha256 } from "./inventory.mjs";
import { route } from "./check.mjs";

function fixture() {
  const source = `const it = Iterator.concat([], [7]);
    if (it.next().value !== 7 || !it.next().done) throw new Error("wrong concatenation");
    if (!delete Iterator.concat) throw new Error("unexpected descriptor");`;
  const row = {path:"test/built-ins/Iterator/concat/independent.js",section:"built-ins",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["iterator-sequencing"],
    includes:[],harness:["assert.js","sta.js"],sha256:sha256(source)};
  return {row,source,profile:"iteratorConcat"};
}

test("Iterator.concat requires its registered feature, path and both modes", () => {
  const {row,profile} = fixture();
  const inventory = {files:new Map([[row.path,row]]),helpers:2,fixtures:0};
  const proof = {path:row.path,profile,sha256:row.sha256,modes:row.modes};
  route(row,profile);
  const {summary} = coverage(inventory,[proof]);
  assert.deepEqual(summary.iteratorConcat,{node:temporalNode,files:1,observations:2});
  assert.equal(summary.temporal.files + summary.upsert.files,0);
  for (const p of ["iteratorPlan","keyedInsert","temporalGetter","constructor","__proto__"]) {
    assert.equal(concatProfile(p),false);
    assert.throws(() => route(row,p));
    assert.throws(() => coverage(inventory,[{...proof,profile:p}]));
  }
  for (const edit of [{features:[]},{features:["iterator-sequencing","cross-realm"]},
    {flags:["noStrict"]},{modes:["strict"]},{phase:"runtime"},{includes:["unknown.js"]},
    {harness:[]},{path:row.path.replace("/concat/","/from/")}])
    assert.throws(() => concatMetadata({...row,...edit},profile));
});

test("Iterator.concat runs once in each fresh native Script realm",
    {skip:!process.env.TEST262_TEMPORAL_NODE}, () => {
  const item = fixture();
  const helpers = new Map(item.row.harness.map(name => [name,""]));
  assert.deepEqual(observeConcat([item],helpers),{node:temporalNode,files:1,observations:2});
  assert.throws(() => observeUpsert([item],helpers));
  assert.throws(() => observeTemporal([item],helpers));
  assert.throws(() => observeConcat([item,item],helpers));
  assert.throws(() => observeConcat([{...item,source:item.source+" "}],helpers));
  assert.throws(() => observeConcat([item],new Map()));
});
