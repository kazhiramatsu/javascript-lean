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
