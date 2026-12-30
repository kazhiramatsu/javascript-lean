import assert from "node:assert/strict";
import test from "node:test";
import { route, selectorFor } from "./check.mjs";
import { differenceMetadata } from "./coverage.mjs";
import {
  legacyRegExpDifferences, legacyRegExpMatchPath, legacyRegExpMessage,
  legacyRegExpProfile, validateLegacyRegExp, validateLegacyProbe,
} from "./regexp-legacy-review.mjs";
import {
  regExpLegacyAccessPaths, regExpLegacyAccessExpected, regExpLegacyAccessRevision,
} from "./regexp-legacy-access.mjs";

const sample = {
  "path": "test/annexB/built-ins/RegExp/legacy-accessors/input/this-cross-realm-constructor.js",
  "modes": [
    "sloppy",
    "strict"
  ],
  "flags": [],
  "features": [
    "legacy-regexp",
    "cross-realm",
    "Reflect",
    "Reflect.set"
  ],
  "includes": [],
  "harness": [
    "assert.js",
    "sta.js"
  ],
  "phase": "positive",
  "type": null,
  "sha256": "82b6ead1ccfc4930f15291af18e3d2b57fb588243ccef3f82bde29cf5c817c64"
};
const compile = regExpLegacyAccessPaths.find(path => path.endsWith("this-subclass-instance.js"));
const mode = "v25.2.1";

test("legacy RegExp differences stay separate from the matching descriptor", () => {
  const matched = {...sample, path:legacyRegExpMatchPath,
    features:["legacy-regexp"],includes:["propertyHelper.js"],
    harness:["assert.js","sta.js","propertyHelper.js"],
    sha256:"a7cc7420ff4f5411fb91b160b187cc91419f01098c57b6565913a19014f73410"};
  const name = legacyRegExpProfile(matched.path);
  route(matched,name);
  assert.throws(() => differenceMetadata(matched,name));
  for (const path of regExpLegacyAccessPaths) {
    assert.equal(selectorFor(legacyRegExpProfile(path)),"test262/SuggestRegExpLegacy.lean");
  }
  const profile = legacyRegExpProfile(sample.path);
  route(sample,profile);
  differenceMetadata(sample,profile);
  assert.throws(() => differenceMetadata(sample,name));
  assert.throws(() => route(sample,"regExpLegacyDerived"));
  assert.throws(() => route(matched,"regExpLegacyMatch"));
});

function observation(path,replace) {
  const rows = () => regExpLegacyAccessExpected(path).map(([k,op,v]) => [k,op,replace(k,op,v)]);
  return {node:"25.2.1",proposal:regExpLegacyAccessRevision,
    observations:{[path]:{sloppy:rows(),strict:rows()}}};
}

test("legacy review binds every path to one profile and keeps matching input separate",() => {
  assert.equal(legacyRegExpDifferences.length,25);
  assert.ok(!legacyRegExpDifferences.includes(legacyRegExpMatchPath));
  assert.equal(new Set(regExpLegacyAccessPaths.map(legacyRegExpProfile)).size,6);
  assert.equal(legacyRegExpProfile("unknown.js"),undefined);
  assert.equal(legacyRegExpMessage(legacyRegExpMatchPath),null);
  assert.equal(legacyRegExpMessage(compile),
    "Expected a TypeError to be thrown but no exception was thrown at all");
  assert.equal(legacyRegExpMessage(sample.path),
    "RegExp.input getter throws for cross-realm receiver " +
    "Expected a TypeError to be thrown but no exception was thrown at all");
  const group = legacyRegExpDifferences.find(x => x.endsWith("/lastParen/prop-desc.js"));
  assert.equal(legacyRegExpMessage(group),
    "`set` property Expected SameValue(«function set lastParen() { [native code] }», «undefined») to be true");
  const ok = observation(legacyRegExpMatchPath,(_k,_op,v)=>v);
  assert.equal(validateLegacyProbe(ok,legacyRegExpMatchPath,mode),0);
  ok.observations[legacyRegExpMatchPath].strict.at(-1)[2] = "false";
  assert.throws(()=>validateLegacyProbe(ok,legacyRegExpMatchPath,mode));
});

test("legacy review enforces digests and host permissions",() => {
  validateLegacyRegExp(sample,"regExpLegacyForeign");
  assert.throws(()=>validateLegacyRegExp(sample,"regExpLegacyDerived"));
  for (const patch of [{features:sample.features.slice(0,-1)},{modes:["strict"]},
    {sha256:"0".repeat(64)},{harness:["assert.js"]},{path:compile}]) {
    assert.throws(()=>validateLegacyRegExp({...sample,...patch}));
  }
});

test("unchanged first failure cannot hide changes to later accessors",() => {
  const p = sample.path;
  const data = observation(p,(_k,op)=>op === "set.foreign" ? "return:boolean" : "return:string");
  assert.equal(validateLegacyProbe(data,p,mode),8);
  assert.throws(()=>validateLegacyProbe(data,p,"v26.15.1"));
  data.observations[p].strict.at(-1)[2] = "local:TypeError";
  assert.throws(()=>validateLegacyProbe(data,p,mode));
  const ok = observation(compile,()=>"same");
  assert.equal(validateLegacyProbe(ok,compile,mode),4);
  ok.observations[compile].sloppy[1][2] = "return:object";
  assert.throws(()=>validateLegacyProbe(ok,compile,mode));
});
