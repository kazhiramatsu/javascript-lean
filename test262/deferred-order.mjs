// Run exactly the pinned static import graphs in an isolated native
// loader. The first execution uses the original harness. A fresh child
// records the actual arrays at each comparison for the second pass.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { basename, dirname, isAbsolute, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import graphs from "./deferred-order.json" with { type:"json" };

const entry = fileURLToPath(import.meta.url);
const flag = "--js-defer-import-eval";
const runtime = "v26.15.1";
const done = "doneprintHandle.js", compare = "compareArray.js";
const property = "propertyHelper.js", asyncHelpers = "asyncHelpers.js", deep = "deepEqual.js";
const hashes = new Map([...scripts,
  [asyncHelpers,"9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"],
  [deep,"b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525"],
  [property,"e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
  [done,"01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
  [compare,"3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const cycle = p => p === "moduleDeferredCycle" || p === "moduleDeferredCycleAsync";
const helpersByKind = new Map([
  ["moduleDeferredIdentity",[]],
  ["moduleDeferredDelivery",[compare]],
  ["moduleDeferredCoordination",[asyncHelpers]],
  ["moduleDeferredComponent",[]],
  ["moduleDeferredExotic",[property,compare]],
  ["moduleDeferredJSON",[property]],
  ["moduleDeferredTag",[property]],
  ["moduleDeferredReject",[asyncHelpers]],
  ["moduleDeferredThrow",[deep]],
  ["moduleDeferredMissing",[asyncHelpers]],
]);
const tla = p => p === "moduleDeferredAsync" || p === "moduleDeferredCycleAsync" ||
  p === "moduleDeferredCoordination" || p === "moduleDeferredComponent";
const waits = p => tla(p) || p === "moduleDeferredDelivery" || p === "moduleDeferredReject" || p === "moduleDeferredMissing";
export const deferredOrder = p =>
  helpersByKind.has(p) || cycle(p) || p === "moduleDeferredSyntax" || p === "moduleDeferredOrder" || p === "moduleDeferredAsync";
export const orderProfile = path => graphs[path]?.profile;

const parserOnly = p => p === "moduleDeferredIdentity" || p === "moduleDeferredDelivery";
export const orderConflicts = Object.freeze({
  moduleDeferredComponent: {
    path: "test/language/import/import-defer/evaluation-top-level-await/async-cycle-dependency-of-deferred-module/main.js",
    actual: Object.freeze(["B","A-before-await","Middle-before-nsD.z","Middle-after-nsD.z","resolve-blocker","C","A-after-await","D"]),
    message: "Actual [B, A-before-await, Middle-before-nsD.z, Middle-after-nsD.z, resolve-blocker, C, A-after-await, D] and expected [B, A-before-await, resolve-blocker, A-after-await, Middle-before-nsD.z, D, Middle-after-nsD.z, C] should have the same contents. ",
  },
  moduleDeferredDelivery: {
    paths: Object.freeze(
      [
        "test/language/expressions/dynamic-import/import-defer/import-defer-async-module/main.js",
        "test/language/expressions/dynamic-import/import-defer/import-defer-transitive-async-module/main.js",
        "test/language/expressions/dynamic-import/import-defer/import-defer-transitive-async-module/promise-prototype-then-not-called.js",
        "test/language/expressions/dynamic-import/import-defer/sync-dependency-of-deferred-async-module/main.js",
        "test/language/expressions/dynamic-import/import-defer/sync/main.js"
      ]),
    message: "Unexpected identifier 'defer'",
  },
  moduleDeferredIdentity: {
    path: "test/language/import/import-defer/deferred-namespace-object/identity.js", message: "Unexpected token '*'",
  },
});
export function conflictPaths(profile) {
  const conflict = orderConflicts[profile];
  return conflict.paths ?? [conflict.path];
}

export function orderDifference(path) {
  const profile = orderProfile(path);
  if (!Object.hasOwn(orderConflicts,profile)) return null;
  assert.ok(conflictPaths(profile).includes(path),path);
  return {path,message:orderConflicts[profile].message};
}

export function orderMetadata(row,profile,names) {
  const { path } = row, root = "./" + basename(path);
  const async = waits(profile);
  const includes = helpersByKind.get(profile) ??
    (cycle(profile) || profile === "moduleDeferredSyntax" ? [] : [compare]);
  const features = ["import-defer"];
  if (tla(profile) || (profile === "moduleDeferredDelivery" && graphs[path]?.top)) features.push("top-level-await");
  if (profile === "moduleDeferredComponent") features.push("dynamic-import","promise-with-resolvers");
  if (profile === "moduleDeferredJSON") features.push("import-attributes","json-modules");
  assert.ok(deferredOrder(profile),path);
  assert.equal(orderProfile(path),profile,path);
  const {files,views,slots} = graphs[path];
  assert.equal(slots !== undefined,cycle(profile) || profile === "moduleDeferredMissing" || profile === "moduleDeferredCoordination",path);
  assert.equal(row.sha256,files[root].sha256,path);
  assert.equal(views.length > 0,profile === "moduleDeferredComponent" || (!helpersByKind.has(profile) && !!includes.length),path);
  assert.deepEqual([row.phase,row.type,row.modes],["positive",null,["module"]],path);
  assert.deepEqual(row.flags,profile === "moduleDeferredMissing" ? ["async","module"] : async ? ["module","async"] : ["module"],path);
  assert.deepEqual(row.features,features,path);
  assert.deepEqual(row.includes,includes,path);
  assert.deepEqual(row.harness,[...scripts.keys(),...(async ? [done] : []),...includes],path);
  if (names !== undefined) assert.deepEqual(names,Object.keys(files).filter(k => k !== root).sort(),path);
}

function validate({row,profile,source,dependencies,helpers}) {
  const {path} = row;
  orderMetadata(row,profile,dependencies.map(d => d.specifier));
  const root = "./" + basename(path), files = graphs[path].files;
  assert.equal(sha256(source),row.sha256,path);
  for (const d of dependencies) {
    assert.equal(d.path,join(dirname(path),d.specifier),path);
    assert.equal(d.sha256,files[d.specifier].sha256,path);
    assert.equal(sha256(d.source),d.sha256,path);
  }
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const name of row.harness) assert.equal(sha256(helpers[name]),hashes.get(name),name);
  return root;
}

export function measureOrder(test,harness,trace) {
  const helpers = Object.fromEntries(test.row.harness.map(k => [k,harness.get(k)]));
  const input = {...test,helpers,trace};
  validate(input);
  assert.equal(parserOnly(test.profile),false);
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+runtime);
  return JSON.parse(execFileSync(exe,[flag,"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:10000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
}

// The experimental evaluator is never entered for dynamic import.defer.
// Construct a SourceTextModule in an unflagged parser process without
// linking or evaluating it. Observe the host's first rejected token.
function parseOnly(test,harness) {
  const helpers = Object.fromEntries(test.row.harness.map(k => [k,harness.get(k)]));
  validate({...test,helpers});
  const result = execFileSync(process.execPath,["--experimental-vm-modules","--input-type=module","-e",
    "import { SourceTextModule } from 'node:vm';import { readFileSync } from 'node:fs';" +
    "const s=readFileSync(0,'utf8');try {new SourceTextModule(s)} catch(e) {" +
    "if(e.constructor!==SyntaxError)throw e;console.log(JSON.stringify(e.message));}"
  ],{input:test.source,stdio:"pipe",encoding:"utf8",timeout:10000,env:{...process.env,NODE_OPTIONS:""}});
  assert.equal(JSON.parse(result),orderConflicts[test.profile].message,test.row.path);
  return 1;
}

export function observeOrderDifference(test,harness) {
  assert.equal(orderDifference(test.row.path)?.path,test.row.path);
  if (parserOnly(test.profile)) return parseOnly(test,harness);
  assert.equal(test.profile,"moduleDeferredComponent");
  const {path,actual,message} = orderConflicts.moduleDeferredComponent;
  const [expected] = graphs[path].views;
  assert.notDeepEqual(actual,expected,path);
  assert.equal(message,"Actual ["+actual.join(", ")+"] and expected ["+expected.join(", ")+
    "] should have the same contents. ",path);
  // A failing assertion prevents $DONE. Require the unmodified graph to
  // fail identically and capture the precise array at the comparison in
  // a separate realm. Nothing may append after the failure.
  for (const trace of [false,true]) {
    assert.deepEqual(measureOrder(test,harness,trace),{
      failure:message, printed:[], slots:{}, last:actual, arrays:trace ? [actual] : [],
    },path);
  }
  return 1;
}

export function observeOrder(test,harness) {
  assert.equal(orderDifference(test.row.path),null,test.row.path);
  const {path} = test.row, {views,slots = {}} = graphs[path];
  const printed = waits(test.profile) ? ["Test262:AsyncTestComplete"] : [];
  for (const trace of views.length ? [false,true] : [false]) {
    assert.deepEqual(measureOrder(test,harness,trace),{
      failure:null, printed, slots, last:views.at(-1) ?? null, arrays:trace ? views : [],
    },path);
  }
  return 1;
}

function install({row,source,dependencies},root) {
  const {path} = row, files = graphs[path].files;
  const code = new Map([[root,source],...dependencies.map(d => [d.specifier,d.source])]);
  const urls = new Map([...code.keys()].map(s => [s,"js-lean://order/"+s.slice(2)]));
  const names = new Map([...urls].map(([name,url]) => [url,name]));
  const loads = [], resolutions = new Set();
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      assert.deepEqual({...importAttributes},name.endsWith(".json") ? {type:"json"} : {},path);
      const parent = parentURL === import.meta.url ? null : names.get(parentURL);
      assert.ok(parent === null ? name === root : files[parent]?.links.includes(name),path);
      resolutions.add(JSON.stringify([parent,name]));
      if (files[parent] && graphs[path].profile === "moduleDeferredMissing" && name === "./missing.js")
        throw new TypeError("Absent module in the closed input graph");
      assert.ok(code.has(name),path);
      return {shortCircuit:true,url:urls.get(name)};
    },
    load(url) {
      const name = names.get(url);
      assert.ok(name,path);
      loads.push(name);
      return {format:name.endsWith(".json") ? "json" : "module",source:code.get(name),shortCircuit:true};
    },
  });
  return {hook,verify() {
    const required = new Set([JSON.stringify([null,root])]);
    for (const [parent,record] of Object.entries(files)) {
      for (const name of record.links) required.add(JSON.stringify([parent,name]));
    }
    assert.deepEqual(resolutions,required,path);
    assert.deepEqual(loads.sort(),[...code.keys()].sort(),path);
  }};
}

async function check(test) {
  const root = validate(test), {row,helpers} = test;
  assert.equal(parserOnly(test.profile),false);
  assert.equal(process.version,runtime);
  assert.ok(process.execArgv.includes(flag));
  const printed = [], arrays = [];
  const completion = Promise.withResolvers();
  if (row.flags.includes("async")) globalThis.print = message => {
    printed.push(message);
    completion.resolve();
  };
  for (const name of row.harness) {
    new Script(helpers[name],{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  assert.ok(!Object.hasOwn(globalThis,"evaluations"));
  const observed = Object.keys(graphs[row.path].slots ?? {});
  for (const name of observed) assert.ok(!Object.hasOwn(globalThis,name),name);
  if (test.trace) {
    const compareArray = globalThis.assert.compareArray;
    globalThis.assert.compareArray = function (...args) {
      assert.equal(args[0],globalThis.evaluations);
      arrays.push(Array.from(args[0]));
      return Reflect.apply(compareArray,this,args);
    };
  }
  const graph = install(test,root);
  let failure = null;
  try {
    const ns = await import(root);
    assert.deepEqual(Object.keys(ns),[],row.path);
    if (waits(test.profile)) await completion.promise;
  } catch (error) {
    if (error?.constructor !== globalThis.Test262Error) throw error;
    failure = error.message;
  } finally {
    graph.hook.deregister();
  }
  graph.verify();
  await new Promise(resolve => setImmediate(resolve));
  const last = globalThis.evaluations;
  if (!graphs[row.path].views.length) assert.ok(!Object.hasOwn(globalThis,"evaluations"));
  else assert.ok(Array.isArray(last));
  const slots = Object.fromEntries(observed.map(name => {
    assert.ok(Object.hasOwn(globalThis,name),name);
    const value = globalThis[name];
    if (typeof value === "boolean" || Number.isSafeInteger(value)) return [name,value];
    assert.equal(Object.getPrototypeOf(value),TypeError.prototype,name);
    return [name,"TypeError"];
  }));
  return {failure,printed,slots,last:last ?? null,arrays};
}

if (process.argv[1] === entry) {
  const test = JSON.parse(readFileSync(0,"utf8"));
  console.log(JSON.stringify(await check(test)));
}
