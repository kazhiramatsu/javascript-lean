// Native static import defer support is available only on the pinned
// secondary runtime with its experimental flag. Every child receives one
// hash-locked, closed graph. Dynamic deferred calls are never enabled here.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { basename, dirname, isAbsolute, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import manifest from "./deferred-graphs.json" with { type:"json" };

const entry = fileURLToPath(import.meta.url);
const setup = "./setup_FIXTURE.js";
const base = "js-lean://deferred/";
const flag = "--js-defer-import-eval";
const privateFlag = "--js-nonextensible-applies-to-private";
const runtime = "v26.15.1";

export const deferredProfile = path => Object.hasOwn(manifest.roots,path) ?
  path.endsWith("/ignore-private-name-access.js") ? "moduleDeferredPrivate" : "moduleDeferred" : undefined;
export const deferred = profile => profile === "moduleDeferred" || profile === "moduleDeferredPrivate";

export function validateDeferred(row,profile,names) {
  const { path } = row;
  assert.ok(deferred(profile),path);
  assert.equal(deferredProfile(path),profile,path);
  const known = manifest.roots[path];
  assert.equal(row.sha256,known.sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.flags,["generated","module"],path);
  assert.deepEqual(row.features,profile === "moduleDeferredPrivate"
    ? ["import-defer","nonextensible-applies-to-private"] : ["import-defer"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,[...scripts.keys()],path);
  if (names !== undefined) assert.deepEqual(names,[known.dependency,setup],path);
}

function validate({row,profile,source,dependencies,helpers}) {
  const { path } = row;
  validateDeferred(row,profile,dependencies.map(d => d.specifier));
  assert.equal(sha256(source),row.sha256,path);
  for (const d of dependencies) {
    assert.equal(d.path,join(dirname(path),d.specifier),path);
    assert.equal(d.sha256,manifest.inputs[d.specifier],path);
    assert.equal(sha256(d.source),d.sha256,path);
  }
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const [name,hash] of scripts) assert.equal(sha256(helpers[name]),hash,path);
}

export function measureDeferred(test,harness) {
  const helpers = Object.fromEntries(test.row.harness.map(k => [k,harness.get(k)]));
  const input = {...test,helpers};
  validate(input);
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+runtime);
  const flags = input.profile === "moduleDeferredPrivate" ? [flag,privateFlag] : [flag];
  return JSON.parse(execFileSync(exe,[...flags,"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:10000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
}

export const deferredConflicts = Object.freeze({
  moduleDeferred: {
    message:"It triggers evaluation",
    names:["trigger-exported-string-super-property-set-exported.js",
      "trigger-not-exported-string-super-property-set-exported.js"],
  },
});

export const deferredRoot = "test/language/import/import-defer/evaluation-triggers/";

export function deferredDifference(path) {
  const mismatch = deferredConflicts[deferredProfile(path)];
  return mismatch?.names.some(n => deferredRoot+n === path) ? mismatch.message : null;
}

// Reproduce both the original assertion and the complete effect trace.
// Positive observations and engine disagreements must use different paths.
export function observeDeferred(test,harness,disagreement = false) {
  const { row } = test, path = row.path;
  const failure = deferredDifference(path);
  assert.equal(failure !== null,disagreement,path);
  const events = !failure && manifest.roots[path].evaluates ? ["dep"] : [];
  assert.deepEqual(measureDeferred(test,harness),{failure,events},path);
  return 1;
}

function install({row,source,dependencies}) {
  const root = "./" + basename(row.path);
  const files = new Map([[root,source],...dependencies.map(d => [d.specifier,d.source])]);
  const urls = new Map([...files.keys()].map(s => [s,base+s.slice(2)]));
  const byURL = new Map([...urls].map(([key,url]) => [url,key]));
  const loads = [], resolutions = [];
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      assert.deepEqual(Object.keys(importAttributes),[],row.path);
      assert.ok(parentURL === import.meta.url ? name === root :
        parentURL === urls.get(root) && name !== root && files.has(name),row.path);
      resolutions.push(name);
      return {shortCircuit:true,url:urls.get(name)};
    },
    load(url) {
      const name = byURL.get(url);
      assert.ok(name,row.path);
      loads.push(name);
      return {format:"module",source:files.get(name),shortCircuit:true};
    },
  });
  return {root,hook,verify() {
    assert.deepEqual(resolutions,[root,setup,dependencies[0].specifier],row.path);
    assert.deepEqual(loads.sort(),[...files.keys()].sort(),row.path);
  }};
}

async function check(test) {
  validate(test);
  const {row,helpers} = test;
  assert.equal(process.version,runtime);
  assert.ok(process.execArgv.includes(flag));
  assert.equal(process.execArgv.includes(privateFlag),test.profile === "moduleDeferredPrivate");
  for (const name of row.harness) {
    new Script(helpers[name],{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  assert.ok(!Object.hasOwn(globalThis,"evaluations"));
  const graph = install(test);
  let failure = null;
  try {
    const namespace = await import(graph.root);
    assert.deepEqual(Object.keys(namespace),[],row.path);
  } catch (error) {
    if (error?.constructor !== globalThis.Test262Error) throw error;
    failure = error.message;
  } finally {
    graph.hook.deregister();
  }
  graph.verify();
  assert.ok(Array.isArray(globalThis.evaluations),row.path);
  return {failure,events:globalThis.evaluations};
}

// The upstream trigger tests ignore the actual value of "then". Compare
// this separately to ModuleDeferred.then_absent before and after ownKeys.
// The experimental host leaks the hoisted binding but does not evaluate
// the body on those reads. Count this separately from Test262 coverage.
export function compareDeferredKeys() {
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node "+runtime);
  const child = "globalThis.entries.push('ran');export function then(cb){cb()}";
  const source = `
import defer * as ns from "data:text/javascript,${encodeURIComponent(child)}";
globalThis.entries = [];
function inspect() {
  const d = Object.getOwnPropertyDescriptor(ns,"then");
  return [typeof ns.then, "then" in ns, typeof d?.value, entries.length];
}
const before = inspect();
const own = Reflect.ownKeys(ns).map(String);
const after = inspect();
console.log(JSON.stringify([process.version,ns[Symbol.toStringTag],before,own,after,entries]));`;
  const result = JSON.parse(execFileSync(exe,[
    flag,"--unhandled-rejections=strict","--input-type=module","--eval",source,
  ],{encoding:"utf8",timeout:10000,stdio:"pipe",env:{...process.env,NODE_OPTIONS:""}}));
  assert.deepEqual(result,[runtime,"Deferred Module",["function",true,"function",0],
    ["then","Symbol(Symbol.toStringTag)"],["function",true,"function",1],["ran"]]);
  return {runtime,flag,reads:6,differences:6,evaluations:1};
}

if (process.argv[1] === entry) {
  const test = JSON.parse(readFileSync(0,"utf8"));
  console.log(JSON.stringify(await check(test)));
}
