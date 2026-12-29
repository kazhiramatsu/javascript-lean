// Native source-phase links require the main realm's module loader.
// A disposable process admits only the pinned graph and its helper bytes.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Script, SourceTextModule } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import manifest from "./source-graphs.json" with { type: "json" };

const entry = fileURLToPath(import.meta.url);
const hostName = "<module source>";
const hostURL = "data:application/wasm;base64,AGFzbQEAAAA=";
const base = "js-lean://source/";
export const exportConflict = "test/language/module-code/ambiguous-export-bindings/" +
  "namespace-unambiguous-if-import-source-and-export.js";
export const exportMessage = "The requested module './namespace-import-source-and-export-reexport_FIXTURE.js'" +
  " contains conflicting star exports for name 'mod'";

export const nativeProfile = path => Object.hasOwn(manifest,path) ? "moduleSourceExport" : undefined;

export function validateExport(row,profile,names) {
  const {path} = row;
  assert.equal(profile,"moduleSourceExport",path);
  assert.equal(nativeProfile(path),profile,path);
  assert.equal(row.sha256,manifest[path].sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.modes,["module"],path);
  assert.deepEqual(row.flags,["module"],path);
  assert.deepEqual(row.features,["source-phase-imports","source-phase-imports-module-source"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.harness,[...scripts.keys()],path);
  if (names !== undefined) assert.deepEqual(names,Object.keys(manifest[path].inputs),path);
}

function validate({row,profile,source,dependencies,helpers,conflict}) {
  const {path} = row;
  validateExport(row,profile,dependencies.map(d => d.specifier));
  assert.equal(conflict,path === exportConflict,path);
  assert.equal(sha256(source),row.sha256,path);
  for (const d of dependencies) {
    assert.equal(d.path,join(dirname(path),d.specifier),path);
    assert.equal(d.sha256,manifest[path].inputs[d.specifier],path);
    assert.equal(sha256(d.source),d.sha256,path);
  }
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const [name,hash] of scripts) assert.equal(sha256(helpers[name]),hash,path);
}

export function observeSourceGraph(test,harness,conflict = false) {
  const helpers = Object.fromEntries(test.row.harness.map(k => [k,harness.get(k)]));
  const input = {...test,helpers,conflict};
  validate(input);
  for (const trace of conflict ? [false] : [false,true]) {
    const output = execFileSync(process.execPath,[
      "--experimental-vm-modules","--unhandled-rejections=strict",entry,
    ],{input:JSON.stringify({...input,trace}),stdio:"pipe",encoding:"utf8",timeout:10000,
      env:{...process.env,NODE_OPTIONS:""}});
    assert.equal(output,"verified\n",test.row.path);
  }
  return 1;
}

function prepareGraph({row,source,dependencies,conflict}) {
  const root = "./" + basename(row.path);
  const files = new Map([[root,source],...dependencies.map(d => [d.specifier,d.source])]);
  const leaves = dependencies.slice(0,conflict ? 2 : 1).map(d => d.specifier);
  const direct = dependencies.at(-1).specifier;
  const edges = new Map([[root,[[direct,"evaluation"]]]]);
  if (conflict) edges.set(direct,leaves.map(x => [x,"evaluation"]));
  for (const name of leaves) edges.set(name,[[hostName,"source"]]);
  for (const [name,text] of files) {
    const mod = new SourceTextModule(text);
    assert.deepEqual(mod.moduleRequests.map(r => [r.specifier,r.phase]),edges.get(name),name);
    for (const request of mod.moduleRequests) assert.deepEqual(Object.keys(request.attributes),[],name);
  }
  const urls = new Map([...files.keys()].map(s => [s,base+s.slice(2)]));
  urls.set(hostName,hostURL);
  const byURL = new Map([...urls].map(([key,url]) => [url,key]));
  const loads = [], resolutions = [];
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      const parent = parentURL === import.meta.url ? null : byURL.get(parentURL);
      assert.deepEqual(Object.keys(importAttributes),[],row.path);
      assert.ok(parent === null ? name === root : edges.get(parent)?.some(([x]) => x === name),row.path);
      resolutions.push([parent,name]);
      return {shortCircuit:true,url:urls.get(name)};
    },
    load(url,context,next) {
      const name = byURL.get(url);
      assert.ok(name,row.path);
      loads.push(name);
      if (url === hostURL) return next(url,context);
      return {format:"module",source:files.get(name),shortCircuit:true};
    },
  });
  return {root,hook,verify() {
    const expected = [[null,root],[root,direct]];
    for (const leaf of leaves) {
      if (conflict) expected.push([direct,leaf]);
      expected.push([leaf,hostName]);
    }
    assert.deepEqual(resolutions,expected,row.path);
    assert.deepEqual(loads,[...new Set(expected.map(([,x]) => x))],row.path);
  }};
}

async function checkGraph(test) {
  validate(test);
  const {row,helpers,trace,conflict} = test;
  for (const name of row.harness) {
    new Script(helpers[name],{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  const ctor = Object.getPrototypeOf(WebAssembly.Module);
  assert.equal(ctor.name,"AbstractModuleSource",row.path);
  assert.equal("AbstractModuleSource" in globalThis,false,row.path);
  Object.defineProperty(globalThis,"$262",{value:{AbstractModuleSource:ctor}});
  const calls = [];
  if (trace) {
    const original = globalThis.assert;
    globalThis.assert = new Proxy(original,{
      apply(fn,self,args) {
        calls.push(["assert",args[0]]);
        return Reflect.apply(fn,self,args);
      },
      get(fn,key,self) {
        if (key !== "sameValue") return Reflect.get(fn,key,self);
        return function (...args) {
          calls.push(["same",args[0],args[1]]);
          return Reflect.apply(fn.sameValue,this,args);
        };
      },
    });
  }
  const graph = prepareGraph(test);
  try {
    if (conflict) {
      await assert.rejects(import(graph.root),error =>
        error?.constructor === SyntaxError && error.message === exportMessage,row.path);
    } else {
      const namespace = await import(graph.root);
      assert.deepEqual(Object.keys(namespace),[],row.path);
    }
    graph.verify();
    if (trace) assert.deepEqual(calls,[["same","object","object"],["assert",true]],row.path);
  } finally {
    graph.hook.deregister();
  }
}

if (process.argv[1] === entry) {
  await checkGraph(JSON.parse(readFileSync(0,"utf8")));
  console.log("verified");
}
