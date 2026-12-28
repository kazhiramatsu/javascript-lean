// getOrInsert and getOrInsertComputed require a native implementation.
// Check availability even when the script expects a TypeError.
import assert from "node:assert/strict";

const profiles = {
  keyedInsert: [],
  keyedInsertProperties: ["propertyHelper.js"],
  keyedInsertConstructors: ["isConstructor.js"],
  keyedRequest: [],
  keyedRequestStrict: [],
  keyedExtras: [],
  keyedExtrasArray: ["compareArray.js"],
  keyedExtrasDynamic: [],
};
const features = new Set(["Map","WeakMap","Set","Symbol","arrow-function",
  "Reflect.construct","symbols-as-weakmap-keys","upsert"]);

// Only two reviewed programs create a function with an empty body.
// Authenticate both the path and pinned bytes before enabling strings.
const dynamic = new Map(Object.entries({
  "test/built-ins/Map/prototype/getOrInsertComputed/different-types-function-callbackfn-does-not-throw.js": "71b17afc0288c28e262b468e0a15b4d75fcb4c5f8872ab4f39a602a690287189",
  "test/built-ins/WeakMap/prototype/getOrInsertComputed/adds-value-different-callbackfn.js": "a1d9bf27b36af3dd434ff7bd3cb2f9f5f51ea87b1b52f594e74d6291844e01f8"
}));

export const upsertProfile = profile => Object.hasOwn(profiles,profile);
export const upsertPath = path => /^test\/built-ins\/(?:Weak)?Map\/prototype\/getOrInsert(?:Computed)?\//.test(path);

export function upsertMetadata(row,profile) {
  const { path } = row;
  assert.ok(upsertPath(path) && upsertProfile(profile),path);
  const only = profile === "keyedRequestStrict", helpers = profiles[profile];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,only ? ["onlyStrict"] : [],only ? ["strict"] : ["sloppy","strict"],
      helpers,["assert.js","sta.js",...helpers]],path);
  assert.ok(row.features.includes("upsert") && row.features.every(name => features.has(name)),path);
  assert.equal(dynamic.has(path),profile === "keyedExtrasDynamic",path);
  if (dynamic.has(path)) assert.equal(row.sha256,dynamic.get(path),path);
}
