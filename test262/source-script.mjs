// Run the original Script and a traced replay in separate main realms.
// Only manifest sources are admitted. The native module loader sees
// neither filesystem imports nor network URLs.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { dirname, join } from "node:path";
import { setImmediate } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import vm, { Script, constants } from "node:vm";
import { sha256 } from "./inventory.mjs";
import pin from "./source-scripts.json" with { type: "json" };

const entry = fileURLToPath(import.meta.url);
const hostName = "<module source>";
const hostURL = "data:application/wasm;base64,AGFzbQEAAAA=";
const profiles = new Set(Object.values(pin.scripts).map(value => value.profile));
export const nativeScript = profile => profiles.has(profile);
export const nativeScriptProfile = path => Object.hasOwn(pin.scripts,path) ? pin.scripts[path].profile : undefined;

export function validateNativeScript(row,profile,names) {
  const {path} = row;
  assert.ok(nativeScript(profile),path);
  assert.equal(nativeScriptProfile(path),profile,path);
  const spec = pin.scripts[path];
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  const features = ["source-phase-imports"];
  if (profile === "asyncSourceAwait") features.push("source-phase-imports-module-source");
  assert.deepEqual(row.features,features,path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,Object.keys(pin.helpers),path);
  if (names !== undefined) assert.deepEqual(names,Object.keys(spec.inputs),path);
}

function validate({row,profile,source,dependencies,helpers}) {
  const {path} = row;
  validateNativeScript(row,profile,dependencies.map(d => d.specifier));
  assert.equal(sha256(source),row.sha256,path);
  for (const d of dependencies) {
    assert.equal(d.path,join(dirname(path),d.specifier),path);
    assert.equal(d.sha256,pin.scripts[path].inputs[d.specifier],path);
    assert.equal(sha256(d.source),d.sha256,path);
  }
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const [name,hash] of Object.entries(pin.helpers)) assert.equal(sha256(helpers[name]),hash,path);
}

export function observeNativeScript(test,harness) {
  const helpers = Object.fromEntries(test.row.harness.map(k => [k,harness.get(k)]));
  const input = {...test,helpers};
  validate(input);
  for (const mode of test.row.modes) for (const trace of [false,true]) {
    const output = execFileSync(process.execPath,[
      "--experimental-vm-modules","--unhandled-rejections=strict",entry,
    ],{input:JSON.stringify({...input,mode,trace}),stdio:"pipe",encoding:"utf8",timeout:10000,
      env:{...process.env,NODE_OPTIONS:""}});
    assert.equal(output,"verified\n",test.row.path);
  }
  return test.row.modes.length;
}

function sourceObject({row,trace,dependencies}) {
  const {path} = row;
  assert.deepEqual(dependencies,[],path);
  const ctor = Object.getPrototypeOf(WebAssembly.Module);
  assert.equal(ctor.name,"AbstractModuleSource",path);
  assert.equal("AbstractModuleSource" in globalThis,false,path);
  Object.defineProperty(globalThis,"$262",{value:{AbstractModuleSource:ctor}});
  const calls = [], requests = [], loads = [];
  if (trace) for (const k of ["sameValue","notSameValue"]) {
    const fn = globalThis.assert[k];
    globalThis.assert[k] = function (...args) {
      calls.push([k,...args.slice(0,2)]);
      return Reflect.apply(fn,this,args);
    };
  }
  const hook = registerHooks({
    resolve(name,context) {
      assert.equal(name,hostName,path);
      assert.deepEqual(Object.keys(context.importAttributes),[],path);
      requests.push(name);
      return {shortCircuit:true,url:hostURL};
    },
    load(url,context,next) {
      assert.equal(url,hostURL,path);
      loads.push(url);
      return next(url,context);
    },
  });
  return {hook,verify() {
    assert.deepEqual(requests,[hostName],path);
    assert.deepEqual(loads,[hostURL],path);
    if (!trace) return;
    assert.equal(calls.length,3,path);
    const expected = [
      ["sameValue","object","object"],
      ["notSameValue",WebAssembly.Module.prototype,null],
      ["sameValue",ctor.prototype,ctor.prototype],
    ];
    expected.forEach((event,i) => event.forEach((v,j) => assert.ok(Object.is(calls[i][j],v),path)));
  }};
}

async function check(test) {
  validate(test);
  const {row,profile,helpers,trace,mode} = test;
  assert.ok(row.modes.includes(mode),row.path);
  for (const name of row.harness) {
    new Script(helpers[name],{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  const printed = [], arities = [];
  const completed = Promise.withResolvers();
  globalThis.print = value => {
    printed.push(value);
    completed.resolve();
  };
  if (trace) {
    const done = globalThis.$DONE;
    globalThis.$DONE = function (...args) {
      arities.push(args.length);
      return Reflect.apply(done,this,args);
    };
  }
  assert.equal(profile,"asyncSourceAwait",row.path);
  const graph = sourceObject(test);
  try {
    const source = (mode === "strict" ? '"use strict";\n' : "") + test.source;
    const script = new Script(source,{filename:row.path,
      importModuleDynamically:constants.USE_MAIN_CONTEXT_DEFAULT_LOADER});
    assert.equal(script.runInThisContext({timeout:1000}),undefined,row.path);
    await completed.promise;
    await setImmediate();
    assert.deepEqual(printed,["Test262:AsyncTestComplete"],row.path);
    if (trace) assert.deepEqual(arities,[0],row.path);
    graph.verify();
  } finally {
    graph.hook.deregister();
  }
}

if (process.argv[1] === entry) {
  await check(JSON.parse(readFileSync(0,"utf8")));
  console.log("verified");
}
