import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { shadowBase } from "./shadow-base.mjs";
import { shadowGate } from "./shadow-gate.mjs";
import { shadowGlobals } from "./shadow-globals.mjs";
import { shadowSymbol } from "./shadow-symbol.mjs";
import { shadowCatalogue } from "./shadow-catalogue.mjs";
import { shadowOrigin } from "./shadow-origin.mjs";
import { shadowRoute } from "./shadow-route.mjs";
import { shadowEffects } from "./shadow-effects.mjs";
import { shadowCall } from "./shadow-call.mjs";
import { shadowWrap } from "./shadow-wrap.mjs";
import { shadowEval } from "./shadow-eval.mjs";

// TC39 ShadowRealm, Stage 2.7 (2025-02-10). Only the child enables V8's flag.
export const shadowFlag = "--harmony-shadow-realm";
export const shadowNode = "v25.2.1";
const flags = [shadowFlag,"--unhandled-rejections=strict"];
const entry = fileURLToPath(import.meta.url);
const families = [shadowBase,shadowGate,shadowEval,shadowWrap,shadowCall,shadowEffects,shadowRoute,shadowOrigin,shadowCatalogue,shadowSymbol,shadowGlobals];
const registry = new Map();
for (const family of families) {
  for (const [path,record] of family.cases) {
    assert.ok(!registry.has(path),path);
    registry.set(path,{family,record});
  }
}
export const shadowFeature = profile => typeof profile === "string" && profile.startsWith("shadow") &&
  !["shadowExport","shadowGlobalsConfig","shadowGlobalsOrdinary"].includes(profile);
export const shadowProfile = path => registry.get(path)?.record.profile;
export const shadowPaths = profile => [...registry.keys()].filter(p => shadowProfile(p) === profile).sort();

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  ["isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32"],
]);

export function shadowMetadata(row,profile) {
  const record = registry.get(row.path)?.record;
  assert.ok(record && shadowFeature(profile),row.path);
  assert.equal(profile,record.profile,row.path);
  assert.equal(row.sha256,record.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],record.features,record.harness.slice(2),record.harness],row.path);
}

export { shadowProfile as shadowRealmProfile, shadowMetadata as shadowRealmMetadata };

function validate({row,profile,source,scripts}) {
  shadowMetadata(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),row.sha256,row.path);
  assert.deepEqual(Object.keys(scripts),row.harness,row.path);
  for (const name of row.harness) {
    assert.ok(helpers.has(name),name);
    assert.equal(typeof scripts[name],"string",name);
    assert.equal(sha256(scripts[name]),helpers.get(name),name);
  }
}

export function observeShadowCase({row,source,profile},harness) {
  shadowMetadata(row,profile);
  const scripts = Object.fromEntries(row.harness.map(n => [n,harness.get(n)]));
  const input = {row,source,profile,scripts};
  validate(input);
  assert.equal(process.version,shadowNode);
  assert.equal(typeof globalThis.ShadowRealm,"undefined","unflagged parent required");
  const result = JSON.parse(execFileSync(process.execPath,[...flags,entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:12000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  assert.deepEqual(result,{profile,hash:row.sha256,modes:row.modes},row.path);
  return row.modes.length;
}

export function observeShadow(cases,harness) {
  if (!cases.length) return;
  const seen = new Set();
  const failures = [];
  let observations = 0;
  for (const c of cases) {
    const {row} = c;
    assert.ok(!seen.has(row.path),row.path);
    seen.add(row.path);
    try { observations += observeShadowCase(c,harness); }
    catch (cause) { failures.push(new Error(row.path+": "+cause.message,{cause})); }
  }
  if (failures.length) throw new AggregateError(failures,failures.map(e=>e.message).join("\n"));
  return {node:shadowNode,flag:shadowFlag,files:seen.size,observations};
}

function fresh({row,scripts}) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  assert.equal(typeof ctx.ShadowRealm,"function");
  for (const name of row.harness) {
    new Script(scripts[name],{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

if (process.argv[1] === entry) {
  assert.equal(process.version,shadowNode);
  assert.deepEqual(process.execArgv,flags);
  const input = JSON.parse(readFileSync(0,"utf8"));
  validate(input);
  const {row,profile,source} = input;
  const {family,record} = registry.get(row.path);
  const modes = [];
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "")+source;
    const execute = ctx => new Script(text,{filename:row.path}).runInContext(ctx,{timeout:1000});
    const plain = fresh(input);
    const traced = fresh(input);
    assert.notEqual(plain.ShadowRealm,traced.ShadowRealm);
    assert.notEqual(plain.TypeError,traced.TypeError);
    family.observe(plain,record,execute,false);
    family.observe(traced,record,execute,true);
    modes.push(mode);
  }
  console.log(JSON.stringify({profile,hash:sha256(source),modes}));
}
