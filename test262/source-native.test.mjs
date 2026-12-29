import test from "node:test";
import assert from "node:assert/strict";
import graphs from "./source-graphs.json" with { type:"json" };
import scripts from "./source-scripts.json" with { type:"json" };
import { exportConflict, nativeProfile, observeSourceGraph, validateExport } from "./source-native.mjs";
import { nativeScriptProfile, observeNativeScript, validateNativeScript } from "./source-script.mjs";

function rejectChanges(row,profile,inputs,validate,observe) {
  const names = Object.keys(inputs);
  validate(row,profile,names);
  assert.throws(() => validate(row,profile,[...names,"./additional.js"]));
  if (names.length > 1) assert.throws(() => validate(row,profile,names.toReversed()));
  for (const patch of [
    {path:row.path+".js"}, {flags:[]}, {features:[]}, {sha256:"0".repeat(64)},
    {harness:row.harness.toReversed()}, {modes:["sloppy"]}, {phase:"runtime"},
  ]) assert.throws(() => validate({...row,...patch},profile,names));
  // The root hash is checked before the helper text or native loader.
  assert.throws(() => observe({row,profile,source:"",dependencies:names.map(specifier => ({specifier}))},
    new Map(),row.path === exportConflict),e => e.code === "ERR_ASSERTION" && e.expected === row.sha256);
}

test("native source module observations pin the graph, helper set and module goal", () => {
  for (const [path,{sha256,inputs}] of Object.entries(graphs)) {
    const row = {path,sha256,phase:"positive",type:null,modes:["module"],flags:["module"],
      features:["source-phase-imports","source-phase-imports-module-source"],
      includes:[],harness:["assert.js","sta.js"]};
    const profile = nativeProfile(path);
    assert.equal(profile,"moduleSourceExport");
    assert.equal(nativeScriptProfile(path),undefined);
    rejectChanges(row,profile,inputs,validateExport,observeSourceGraph);
    assert.throws(() => validateExport({...row,features:["source-phase-imports"]},profile));
  }
});

test("native async source observations admit only pinned two-mode scripts", () => {
  for (const [path,{sha256,inputs,profile}] of Object.entries(scripts.scripts)) {
    const features = ["source-phase-imports"];
    if (profile === "asyncSourceAwait") features.push("source-phase-imports-module-source");
    const row = {path,sha256,phase:"positive",type:null,modes:["sloppy","strict"],flags:["async"],
      features,includes:["asyncHelpers.js"],harness:Object.keys(scripts.helpers)};
    assert.equal(nativeScriptProfile(path),profile);
    assert.equal(nativeProfile(path),undefined);
    rejectChanges(row,profile,inputs,validateNativeScript,observeNativeScript);
    assert.throws(() => validateNativeScript({...row,includes:[]},profile));
  }
});
