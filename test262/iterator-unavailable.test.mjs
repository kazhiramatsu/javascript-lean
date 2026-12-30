import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { noDiagnostic } from "./inventory.mjs";
import { observe, route } from "./check.mjs";
import { proposalPaths, proposalProfile } from "./iterator-unavailable.mjs";
import differences from "./divergences.json" with { type: "json" };
import targets from "./targets.json" with { type: "json" };

test("proposal proofs stay disjoint from observed and disputed results", () => {
  const observed = new Set([...Object.values(targets).flat(), ...differences.groups.flatMap(g => g.files)]);
  assert.deepEqual(differences.noDiagnostic,noDiagnostic);
  for (const path of proposalPaths) {
    assert.ok(noDiagnostic.includes(path) && !observed.has(path),path);
    assert.deepEqual(targets[proposalProfile(path)],[],path);
    assert.throws(() => observe({row:{path},profile:proposalProfile(path),source:""},new Map()),{name:"AssertionError"});
  }
});

test("a method descriptor proof requires its specific harness, features and both modes", () => {
  const path = "test/built-ins/Iterator/zipKeyed/prop-desc.js", profile = "iteratorDraftMethods";
  const row = {path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    includes:["propertyHelper.js"],harness:["assert.js","sta.js","propertyHelper.js"],features:["joint-iteration"]};
  route(row,profile);
  for (const change of [{modes:["strict"]},{flags:["onlyStrict"]},{includes:[]},{harness:[]},
    {features:["Iterator.prototype.join"]},{path:path+"x"},{phase:"parse"},{type:"TypeError"}])
    assert.throws(() => route({...row,...change},profile));
  assert.throws(() => route(row,"iteratorJoinConstructor"));
  assert.throws(() => route(row,"positive"));
});

test("all six zip matrix scripts require the exact ordered helper list", () => {
  const profile = "iteratorZipBasic";
  const paths = proposalPaths.filter(path => proposalProfile(path) === profile);
  assert.equal(paths.length,6);
  for (const path of paths) {
    const includes = ["compareArray.js","propertyHelper.js","iteratorZipUtils.js"];
    const row = {path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      includes,harness:["assert.js","sta.js",...includes],features:["joint-iteration"]};
    route(row,profile);
    for (const changed of [includes.slice(0,-1),includes.toReversed()]) {
      assert.throws(() => route({...row,includes:changed,harness:["assert.js","sta.js",...changed]},profile));
    }
    assert.throws(() => route({...row,modes:["strict"]},profile));
    assert.throws(() => route(row,"iteratorZipPadding"));
  }
});

test("a runtime gaining any of the methods requires an engine review", () => {
  for (const binary of [process.execPath,process.env.TEST262_TEMPORAL_NODE].filter(Boolean)) {
    const script = `JSON.stringify(["join" in Iterator.prototype,"zip" in Iterator,"zipKeyed" in Iterator])`;
    const status = execFileSync(binary,["-p",script],{encoding:"utf8",timeout:5000});
    assert.deepEqual(JSON.parse(status),[false,false,false],binary);
  }
});

test("a dictionary method proof requires the exact Script, features and helper", () => {
  const path = "test/built-ins/Promise/allKeyed/length.js";
  const profile = "promiseDictionarySurfaceProperty";
  const row = { path,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    includes:["propertyHelper.js"],harness:["assert.js","sta.js","propertyHelper.js"],
    features:["await-dictionary"],sha256:"c38c5ec526b4aeef3b7b52d9f29c3924574c5a14bb7351b772594eac6b31b2f0" };
  route(row,profile);
  for (const change of [{modes:["sloppy"]},{flags:["async"]},{includes:[]},{harness:[]},
    {sha256:"0".repeat(64)},{features:[]},{path:path.replace("allKeyed","allSettledKeyed")}])
    assert.throws(() => route({...row,...change},profile));
  assert.throws(() => route(row,"promiseDictionarySurface"));
  assert.throws(() => route(row,"promiseDictionarySurfaceTry"));
  assert.throws(() => route({...row,path:"test/built-ins/Promise/try/prop-desc.js"},profile));
});

test("a proof-only async Script requires the completion handler before helpers", () => {
  const profile = "promiseDictionaryAbrupt";
  const row = { path:"test/built-ins/Promise/allKeyed/capability-resolve-throws-reject.js", phase:"positive", type:null,
    modes:["sloppy","strict"], flags:["async"], features:["await-dictionary"], includes:["asyncHelpers.js"],
    harness:["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],
    sha256:"843c574ead38ea6f4853a33ef6dfd1ea68c920f7fbef086dfd18931f0bdf60bc" };
  route(row,profile);
  for (const harness of [["assert.js","sta.js","asyncHelpers.js"],
    ["assert.js","sta.js","asyncHelpers.js","doneprintHandle.js"]])
    assert.throws(() => route({...row,harness},profile));
  assert.throws(() => route({...row,flags:[]},profile));
});
