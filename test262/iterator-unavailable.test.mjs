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

test("a runtime gaining any of the methods requires an engine review", () => {
  for (const binary of [process.execPath,process.env.TEST262_TEMPORAL_NODE].filter(Boolean)) {
    const script = `JSON.stringify(["join" in Iterator.prototype,"zip" in Iterator,"zipKeyed" in Iterator])`;
    const status = execFileSync(binary,["-p",script],{encoding:"utf8",timeout:5000});
    assert.deepEqual(JSON.parse(status),[false,false,false],binary);
  }
});
