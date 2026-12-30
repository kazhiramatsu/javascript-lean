import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext, factoryHost } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";
import {
  observeRegExpLegacyAccess, regExpLegacyAccessPaths, regExpLegacyAccessExpected,
  regExpLegacyAccessStatus,
} from "./regexp-legacy-access.mjs";

// Proposal rules are pinned in regexp-legacy-access. Engine expectations
// here come from independent observations on both pinned runtimes.
// Every selected source still has to run as an unmodified Script.
const base = "test/annexB/built-ins/RegExp/";
const first = "v25.2.1";
const paths = new Map([
  ["legacy-accessors/index/prop-desc.js", "e661af664a6ad38d31e0e53e63a62cef392cfed7d133a55b47c3be41382f2cf6"],
  ["legacy-accessors/index/this-cross-realm-constructor.js", "f7f7991d75960b4e2a2fc9a79063a81497b816975c7ca513658b75e14c8362ac"],
  ["legacy-accessors/index/this-not-regexp-constructor.js", "a4caf495e23407215147d2b810a848fd6aa7da3b7b1889666e61b0648bd48a79"],
  ["legacy-accessors/index/this-subclass-constructor.js", "6813fc1aa1b2908100a87e60c85e81f4553630a4a6707a3d0afaa7efcf84752f"],
  ["legacy-accessors/input/prop-desc.js", "a7cc7420ff4f5411fb91b160b187cc91419f01098c57b6565913a19014f73410"],
  ["legacy-accessors/input/this-cross-realm-constructor.js", "82b6ead1ccfc4930f15291af18e3d2b57fb588243ccef3f82bde29cf5c817c64"],
  ["legacy-accessors/input/this-not-regexp-constructor.js", "b8e194eb30d8987e8f4e5ced05e6377daad7235000f642d2648187ccec00280d"],
  ["legacy-accessors/input/this-subclass-constructor.js", "7e733bebdcfe29a769b213a2fa25fbbd6a828b283898d717e91ebd57c880f24a"],
  ["legacy-accessors/lastMatch/prop-desc.js", "e595817a0b4c4011ad226160ca126d7275e7b0322553747d60a0896979f5698c"],
  ["legacy-accessors/lastMatch/this-cross-realm-constructor.js", "4c1108d3bd7aeabd903ef30c2328ddfafc35804cdd1787eac1fea760353c6c28"],
  ["legacy-accessors/lastMatch/this-not-regexp-constructor.js", "565a6fb293ca62c395141478e2461c4eac2832770d06a930914741fdded945e9"],
  ["legacy-accessors/lastMatch/this-subclass-constructor.js", "4965374a667b8f600844696b6a2401f7b33b17f30be5e42e1bf3a433ef2acafe"],
  ["legacy-accessors/lastParen/prop-desc.js", "32ee9b3a654212dca4294b57935485a7ff2619b3ec694a68c83729a137698a28"],
  ["legacy-accessors/lastParen/this-cross-realm-constructor.js", "5469c8f1e613acabdc861f72b5fba53df5917433d1d38b168fe9d01b6cda5ecb"],
  ["legacy-accessors/lastParen/this-not-regexp-constructor.js", "b36e36ab805d518f49d2f81c1a6d47a0bcf8dc61a15ff26958804d635603fbc0"],
  ["legacy-accessors/lastParen/this-subclass-constructor.js", "0af9f1f30b9ff9f78881ed86c18775449fc77985b118be6bc4f4b1db3fda803e"],
  ["legacy-accessors/leftContext/prop-desc.js", "b423876ce729cd68acc184fbec6e0dfac64e504f4a581b7c0dc37f073e074eac"],
  ["legacy-accessors/leftContext/this-cross-realm-constructor.js", "23620e1e567626bc11e40c9c8b804f0fe024cefccf509f3da45665fced5ee365"],
  ["legacy-accessors/leftContext/this-not-regexp-constructor.js", "5df9948c14680f66efe32c6bf01bcdc97992d9c839195c170b891516f5ebe758"],
  ["legacy-accessors/leftContext/this-subclass-constructor.js", "e2029217aa143436dd084b7defc146d21a94f8496f9dfd0c05409180296798f3"],
  ["legacy-accessors/rightContext/prop-desc.js", "73792fc4ca2b57e2cb0da139a9530c520cd299792c19dceac78b96d28614bf0f"],
  ["legacy-accessors/rightContext/this-cross-realm-constructor.js", "fd639af7a27633dc3c6d226d4e35b3fb6ceb8401fba71279990389b7fcf990ad"],
  ["legacy-accessors/rightContext/this-not-regexp-constructor.js", "7e6e91e0f9c615aab41c1f999cc7d9fb177fa50b01ed8d7d1d4b8526f919bc26"],
  ["legacy-accessors/rightContext/this-subclass-constructor.js", "ad5bdb8c871b20aae43d462b38f08aaa42f9e853a410bb838d4c4169b3830b28"],
  ["prototype/compile/this-cross-realm-instance.js", "15c8aad89fc40f7629be8274c3f1910a142e3f5e39e0671e52bdc4298724419f"],
  ["prototype/compile/this-subclass-instance.js", "ecca370a493628442e777e9b0f9cdb6769337af16a9468aa8cd04c140f39ec15"],
].map(([tail,sha]) => [base+tail,sha]));
assert.deepEqual([...paths.keys()].sort(),[...regExpLegacyAccessPaths].sort());

const profiles = new Map([
  ["this-cross-realm-constructor.js","regExpLegacyForeign"],
  ["this-subclass-constructor.js","regExpLegacyDerived"],
  ["this-not-regexp-constructor.js","regExpLegacyDirect"],
  ["prop-desc.js","regExpLegacyDescriptor"],
  ["this-cross-realm-instance.js","regExpLegacyCompileForeign"],
  ["this-subclass-instance.js","regExpLegacyCompileDerived"],
]);

export const legacyRegExpProfiles = Object.freeze([...profiles.values()]);
export const legacyRegExpMatchPath = base + "legacy-accessors/input/prop-desc.js";
export const legacyRegExpDifferences = Object.freeze(
  [...paths.keys()].filter(path => path !== legacyRegExpMatchPath));
export function legacyRegExpProfile(path) {
  return paths.has(path) ? profiles.get(path.split("/").at(-1)) : undefined;
}

export function validateLegacyRegExp(row, profile = legacyRegExpProfile(row.path)) {
  const path = row.path;
  assert.ok(paths.has(path), path);
  assert.equal(profile, legacyRegExpProfile(path),path);
  const features = ["legacy-regexp"];
  const includes = [];
  switch (profile) {
    case "regExpLegacyDescriptor":
      includes.push("propertyHelper.js"); break;
    case "regExpLegacyForeign":
      features.push("cross-realm","Reflect");
      if (path.includes("/input/")) features.push("Reflect.set");
      break;
    case "regExpLegacyDerived":
    case "regExpLegacyCompileDerived":
      features.push("class"); break;
    case "regExpLegacyCompileForeign":
      features.push("cross-realm"); break;
    case "regExpLegacyDirect": break;
    default: assert.fail("unknown legacy RegExp case");
  }
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

function baseline([key,op,value]) {
  let have = value;
  if (key === "compile") have = "same";
  else if (op === "descriptor") have = "accessor:get/set";
  else if (op.startsWith("get.") && op !== "get.type") have = "return:string";
  else if (op.startsWith("set.") && op !== "set.type") {
    have = op === "set.foreign" ? "return:boolean" :
      op === "set.subclass" ? "return:string" : "return:undefined";
  }
  return [key,op,have];
}

export function validateLegacyProbe(data,path,version) {
  assert.equal("v"+data.node,version);
  const status = regExpLegacyAccessStatus(data,path);
  assert.equal(status.matches,path === legacyRegExpMatchPath,path);
  const rows = regExpLegacyAccessExpected(path).map(baseline);
  for (const mode of ["sloppy","strict"]) {
    assert.deepEqual(Array.from(data.observations[path][mode], x => Array.from(x)),rows,path+" "+mode);
  }
  return status.differences.length;
}

const blank = () => scriptContext({codeGeneration:{strings:false,wasm:false}});
function descriptorLabel(key) {
  return "function set " + key + "() { [native code] }";
}

// Observe native rendering in an isolated realm. A pass through the
// assertion helper must independently report the same full rendering.
function checkLabel(path) {
  if (legacyRegExpProfile(path) !== "regExpLegacyDescriptor" || path === legacyRegExpMatchPath) return;
  const [[key]] = regExpLegacyAccessExpected(path);
  const context = blank();
  context.key = key;
  const text = new Script("String(Object.getOwnPropertyDescriptor(RegExp,key).set)")
    .runInContext(context,{timeout:1000});
  assert.equal(text,descriptorLabel(key));
}

export function legacyRegExpMessage(path) {
  if (path === legacyRegExpMatchPath) return null;
  const [[key]] = regExpLegacyAccessExpected(path);
  const suffix = "Expected a TypeError to be thrown but no exception was thrown at all";
  const prefix = "RegExp." + key + " getter throws for ";
  switch (legacyRegExpProfile(path)) {
    case "regExpLegacyForeign": return prefix + "cross-realm receiver " + suffix;
    case "regExpLegacyDerived": return prefix + "subclass receiver " + suffix;
    case "regExpLegacyDirect": return prefix + "property descriptor receiver " + suffix;
    case "regExpLegacyDescriptor": {
      const label = key === "$1" ? "$1 setter" : "`set` property";
      return label + " Expected SameValue(«" + descriptorLabel(key) + "», «undefined») to be true";
    }
    case "regExpLegacyCompileForeign":
    case "regExpLegacyCompileDerived": return suffix;
    default: assert.fail("unknown legacy RegExp path");
  }
}

function run({row,source,profile},harness) {
  validateLegacyRegExp(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  checkLabel(row.path);
  const outcomes = row.modes.map(mode => {
    const ctx = blank();
    const after = row.features.includes("cross-realm") ? factoryHost(ctx,1) : null;
    for (const filename of row.harness) {
      const text = harness.get(filename);
      assert.equal(typeof text,"string",filename);
      new Script(text,{filename}).runInContext(ctx,{timeout:1000});
    }
    const failure = ctx.Test262Error;
    assert.equal(typeof failure,"function");
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,
      {filename:row.path});
    let message = null;
    try { script.runInContext(ctx,{timeout:1000}); }
    catch (e) {
      assert.ok(e instanceof failure && e.constructor === failure,row.path);
      assert.equal(typeof e.message,"string");
      message = e.message;
    }
    after?.();
    return {mode,message};
  });
  return {path:row.path,sha256:row.sha256,outcomes};
}

let primaryProbe;
export function observeLegacyRegExp(row,source,harness) {
  assert.equal(process.version,first);
  const trial = run({row,source},harness);
  validateLegacyProbe(primaryProbe ??= observeRegExpLegacyAccess(),row.path,first);
  const message = legacyRegExpMessage(row.path);
  assert.deepEqual(trial.outcomes,row.modes.map(mode => ({mode,message})),row.path);
  return trial.outcomes.length;
}

const file = fileURLToPath(import.meta.url);
function measure(cases,harness,exe) {
  assert.ok(exe && isAbsolute(exe),"missing pinned runtime for legacy RegExp");
  const helpers = [...new Set(cases.flatMap(({row})=>row.harness))]
    .map(name => [name,harness.get(name)]);
  const input = JSON.stringify({cases:cases.map(({row,source,profile}) =>
    ({row,source,profile})),helpers});
  const stdout = execFileSync(exe,[file],{input,encoding:"utf8",timeout:45000,
    stdio:["pipe","pipe","inherit"],env:{...process.env,NODE_OPTIONS:"",NODE_PATH:""}});
  return JSON.parse(stdout);
}

export function validateLegacyBatch(cases,result,version) {
  assert.equal(result.node,version);
  const seen = new Set();
  let observations = 0;
  let records = 0, differences = 0;
  const expected = cases.map(({row,profile,source}) => {
    validateLegacyRegExp(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    assert.ok(!seen.has(row.path),"duplicate legacy Script");
    seen.add(row.path);
    differences += validateLegacyProbe(result.probe,row.path,version);
    records += regExpLegacyAccessExpected(row.path).length * row.modes.length;
    const message = legacyRegExpMessage(row.path);
    const outcomes = row.modes.map(mode => ({mode,message}));
    observations += outcomes.length;
    return {path:row.path,sha256:row.sha256,outcomes};
  });
  assert.deepEqual(result.rows,expected);
  return {node:version,files:cases.length,observations,records,differences};
}

export function compareLegacyRegExps(separate,harness) {
  const cases = separate.filter(c => legacyRegExpProfiles.includes(c.profile));
  if (!cases.length) return null;
  const other = measure(cases,harness,process.env.TEST262_TEMPORAL_NODE);
  return validateLegacyBatch(cases,other,temporalNode);
}

export function legacyRegExpCapabilities(inv) {
  const cases = regExpLegacyAccessPaths.map(path => {
    const row = inv.files.get(path);
    return {row,source:inv.read(row),profile:legacyRegExpProfile(path)};
  });
  const output = [measure(cases,inv.harness,process.execPath)];
  if (process.env.TEST262_TEMPORAL_NODE) {
    output.push(measure(cases,inv.harness,process.env.TEST262_TEMPORAL_NODE));
  }
  return output;
}

if (process.argv[1] === file) {
  const {cases,helpers} = JSON.parse(readFileSync(0,"utf8"));
  const harness = new Map(helpers);
  const rows = cases.map(c => run(c,harness));
  const probe = observeRegExpLegacyAccess();
  console.log(JSON.stringify({node:process.version,rows,probe}));
}
