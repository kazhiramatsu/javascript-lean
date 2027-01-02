import assert from "node:assert/strict";
import test from "node:test";
import { concatMetadata, concatProfile, concatStepPath, concatStepMessage,
  validateConcatStep, checkConcatStepCases } from "./iterator-concat.mjs";
import { observeConcat, observeTemporal, observeUpsert, temporalNode } from "./temporal.mjs";
import { coverage } from "./coverage.mjs";
import { differences } from "./publish.mjs";
import { pin, sha256 } from "./inventory.mjs";
import { route, disagreements } from "./check.mjs";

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
  const base = {path:row.path,profile,sha256:row.sha256,modes:row.modes};
  route(row,profile);
  const onlySource = {...base,audit:{"Case1.proved":[]}};
  assert.throws(() => coverage(inventory,[onlySource]), assert.AssertionError);
  const proof = {...base,audit:{"Case1.proved":[],"Case1.composed":["propext"]}};
  const {summary} = coverage(inventory,[proof]);
  assert.deepEqual(summary.composition.profiles[profile],{files:1,variants:2});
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

test("An abrupt step gets its own proof and no credit for agreement", () => {
  const row = {...fixture().row,path:concatStepPath,
    sha256:"0b102669a9fc35b12f9c364d29cecf55196b06109194beed955f7e56d30c199e"};
  const profile = "iteratorConcatSteps";
  const proof = {...row,profile};
  const inventory = {files:new Map([[row.path,row]]), read:() => ""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    files:[row.path],message:concatStepMessage};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  assert.equal(disagreements(inventory,[],manifest).length,1);
  assert.throws(() => disagreements(inventory,[{row}],manifest));
  assert.throws(() => coverage(inventory,[proof]));
  assert.throws(() => coverage(inventory,[],[{...proof,profile:"iteratorConcat"}]));
  for (const bad of [{files:[]},{message:"wrong"},{observed:"normal"}])
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...bad}]}));
  for (const bad of [{sha256:"wrong"},{features:["iterator-sequencing","iterator-helpers"]},
    {modes:["strict"]},{path:fixture().row.path}]) assert.throws(() => validateConcatStep({...row,...bad},profile));
  const {summary,rows} = coverage(inventory,[],[proof]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.iteratorConcat.files,0);
  assert.equal(differences(summary,rows).split(row.path).length,2);
});

test("Each step failure needs exactly one close and a completed result in Node.js 26", () => {
  const cases = ["next","done","value","primitive"].map(site => ({
    site, outcome:site === "primitive" ? "TypeError" : "sentinel", events:["return"], completed:true,
  }));
  checkConcatStepCases(cases);
  assert.throws(() => checkConcatStepCases(cases.slice(1)));
  for (const [i,row] of cases.entries()) {
    for (const bad of [{site:"wrong"},{outcome:"normal"},{events:[]},{events:["return","return"]},{completed:false}])
      assert.throws(() => checkConcatStepCases(cases.with(i,{...row,...bad})));
  }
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
