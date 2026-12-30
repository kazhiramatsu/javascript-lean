import { shadowConfigPath, shadowOrdinaryPath } from "./shadow-ordinary.mjs";
import { shadowExportPath } from "./shadow-export.mjs";
import assert from "node:assert/strict";
import test from "node:test";
import { ordinaryScript, observe, route } from "./check.mjs";
import { shadowFeature, shadowRealmProfile, shadowPaths, observeShadowCase, observeShadow } from "./shadow-runtime.mjs";
import targets from "./targets.json" with { type: "json" };

const profile = "shadowBase";
const row = {
  path:"test/built-ins/ShadowRealm/instance.js", phase:"positive", type:null,
  flags:[], modes:["sloppy","strict"], includes:[], harness:["assert.js","sta.js"],
  features:["ShadowRealm"], sha256:"ba63ff80a770a3d7afb8bddc935400c132f75397742c7f3da5fc353e1a1ae818",
};

test("ShadowRealm routes require a pinned proposal path and an isolated process", () => {
  assert.equal(typeof globalThis.ShadowRealm,"undefined");
  for (const key of Object.keys(targets).filter(shadowFeature)) {
    assert.deepEqual([...targets[key]].sort(),shadowPaths(key));
  }
  assert.equal(shadowRealmProfile(row.path),profile);
  route(row,profile);
  assert.equal(ordinaryScript({row,profile}),false);
  assert.equal(ordinaryScript({row,profile:"positive"}),false);
  assert.throws(() => observe({row,profile,source:""},new Map()), {name:"AssertionError"});
  assert.equal(observeShadow([],new Map()),undefined);
  assert.throws(() => observeShadowCase({row,profile,source:""},new Map()), {name:"AssertionError"});
});

test("ShadowRealm labels, source, modes and helpers cannot be exchanged", () => {
  for (const change of [{modes:["sloppy"]},{features:[]},{flags:["async"]},{includes:["assert.js"]},
    {harness:[]},{path:row.path+"x"},{sha256:"0".repeat(64)}])
    assert.throws(() => route({...row,...change},profile));
  assert.throws(() => route(row,"positive"));
  assert.throws(() => route(row,"shadowBaseCtor"));
});

test("An export-name disagreement is kept separate from matching ShadowRealm scripts", () => {
  const profile = "shadowExport";
  const source = {...row,path:shadowExportPath,sha256:"a5273544caea62281588331df3fed48d9be4102fae386b4f1b24c6eb9b83b92e"};
  assert.deepEqual(targets[profile],[]);
  route(source,profile);
  assert.equal(shadowFeature(profile),false);
  assert.equal(ordinaryScript({row:source,profile}),false);
  assert.equal(ordinaryScript({row:source,profile:"positive"}),false);
  assert.throws(() => route(source,"shadowGate"));
  assert.throws(() => route(row,profile));
  assert.throws(() => route({...source,flags:["async"]},profile));
  assert.throws(() => observe({row:source,profile,source:""},new Map()),{name:"AssertionError"});
});

test("GlobalThis mismatches and unsupported descriptor enumeration cannot run as ordinary Scripts", () => {
  for (const [profile,path,sha256,features] of [
    ["shadowGlobalsOrdinary",shadowOrdinaryPath,"b13c31d0a5784b1fed20118aef744d26e127582e4b30a882fae69a6e0e9cf9a5",["ShadowRealm"]],
    ["shadowGlobalsConfig",shadowConfigPath,"5f4f5c48f98d7d21d33d19de64f450f5eacda6fd43c9b896aa8671c2e0c16051",["ShadowRealm","Array.prototype.includes"]],
  ]) {
    const source = {...row,path,sha256,features};
    route(source,profile);
    assert.deepEqual(targets[profile],[]);
    assert.equal(shadowFeature(profile),false);
    assert.equal(shadowRealmProfile(path),undefined);
    assert.throws(() => route({...source,sha256:"0".repeat(64)},profile));
    assert.throws(() => route({...source,flags:["noStrict"]},profile));
    assert.throws(() => route(source,"shadowGlobalsAvailable"));
    for (const kind of [profile,"positive"]) {
      const c = {row:source,profile:kind,source:""};
      assert.equal(ordinaryScript(c),false);
      assert.throws(() => observe(c,new Map()),{name:"AssertionError"});
    }
  }
});
