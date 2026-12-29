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

// Direct and indirect access to the same JavaScript module. Its body is
// never evaluated. The error must identify its empty source slot.
function indirect({row,trace,dependencies}) {
  const {path} = row;
  assert.equal(dependencies.length,2,path);
  const [wrapper,leaf] = dependencies;
  const base = "js-lean://indirect/";
  const url = name => base + name.slice(2);
  const file = new Map(dependencies.map(d => [url(d.specifier),d]));
  const records = dependencies.map(d => new vm.SourceTextModule(d.source));
  assert.deepEqual(records[0].moduleRequests.map(r => [r.specifier,r.phase,Object.keys(r.attributes)]),
    [[leaf.specifier,"source",[]]],path);
  assert.deepEqual(records[1].moduleRequests,[],path);
  const calls = [], failures = [], requests = [], loads = [];
  if (trace) {
    const original = globalThis.assert.throwsAsync;
    globalThis.assert.throwsAsync = function (type,callback,message) {
      assert.equal(type,SyntaxError,path);
      assert.equal(typeof callback,"function",path);
      const i = calls.length;
      calls.push(i);
      return Reflect.apply(original,this,[type,() => {
        const p = callback();
        assert.ok(p instanceof Promise,path);
        p.then(undefined,error => failures.push({i,error}));
        return p;
      },message]);
    };
  }
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      assert.ok(name === leaf.specifier || name === wrapper.specifier,path);
      assert.deepEqual(Object.keys(importAttributes),[],path);
      const parent = file.get(parentURL)?.specifier ?? null;
      requests.push([parent,name]);
      return {url:url(name),shortCircuit:true};
    },
    load(id) {
      const d = file.get(id);
      assert.ok(d,path);
      loads.push(d.specifier);
      return {shortCircuit:true,format:"module",source:d.source};
    },
  });
  return {hook,verify() {
    assert.deepEqual(requests,[[null,leaf.specifier],[null,wrapper.specifier],
      [wrapper.specifier,leaf.specifier]],path);
    assert.deepEqual(loads,[leaf.specifier,wrapper.specifier],path);
    if (!trace) return;
    assert.deepEqual(calls,[0,1],path);
    assert.deepEqual(failures.map(f => f.i),calls,path);
    for (const {error} of failures) {
      assert.equal(error.constructor,SyntaxError,path);
      assert.equal(error.code,"ERR_SOURCE_PHASE_NOT_DEFINED",path);
      assert.equal(error.message,"Source phase import object is not defined for module '" + url(leaf.specifier) + "'",path);
    }
  }};
}

// A non-syntax failure during loading must win over the self-import's
// missing binding. No other request can obtain this host error.
function refusal({row,dependencies,trace}) {
  const {path} = row;
  const [gate,phased,ordinary,multiline] = dependencies;
  const base = "js-lean://refusal/";
  const url = name => base + name.slice(2);
  const file = new Map(dependencies.map(d => [url(d.specifier),d]));
  const imports = [ordinary,phased,multiline].map(d => d.specifier);
  const denied = "<do not resolve>";
  for (const d of dependencies) {
    const record = new vm.SourceTextModule(d.source);
    const actual = record.moduleRequests.map(r => [r.specifier,r.phase,Object.keys(r.attributes)]);
    const expected = [[gate.specifier,"evaluation",[]]];
    if (d !== gate) expected.push([denied,d === ordinary ? "evaluation" : "source",[]]);
    assert.deepEqual(actual,expected,d.path);
  }
  const issued = [], thrown = [], caught = [], events = [], loaded = [];
  if (trace) {
    const check = Function.prototype[Symbol.hasInstance];
    Object.defineProperty(SyntaxError,Symbol.hasInstance,{value(value) {
      if (thrown.includes(value)) caught.push(value);
      return Reflect.apply(check,this,[value]);
    }});
  }
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      assert.deepEqual(Object.keys(importAttributes),[],path);
      const parent = file.get(parentURL)?.specifier ?? null;
      events.push([parent,name]);
      if (parent === null) {
        assert.equal(name,imports[issued.length],path);
        assert.equal(thrown.length,issued.length,path);
        if (trace) assert.equal(caught.length,issued.length,path);
        issued.push(name);
      } else if (name === denied) {
        assert.equal(parent,imports[thrown.length],path);
        const error = new TypeError("reserved Test262 input");
        thrown.push(error);
        throw error;
      } else assert.equal(name,gate.specifier,path);
      assert.ok(file.has(url(name)),path);
      return {shortCircuit:true,url:url(name)};
    },
    load(id) {
      const d = file.get(id);
      assert.ok(d,path);
      loaded.push(d.specifier);
      return {shortCircuit:true,format:"module",source:d.source};
    },
  });
  return {hook,verify() {
    assert.deepEqual(issued,imports,path);
    assert.equal(thrown.length,3,path);
    assert.deepEqual(loaded,[imports[0],gate.specifier,...imports.slice(1)],path);
    assert.deepEqual(events.filter(([parent]) => parent !== gate.specifier),
      imports.flatMap(key => [[null,key],[key,gate.specifier],[key,denied]]),path);
    if (trace) {
      assert.equal(caught.length,3,path);
      caught.forEach((e,i) => assert.equal(e,thrown[i],path));
    }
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
  assert.ok(nativeScript(profile),row.path);
  const graph = profile === "asyncSourceRefusal" ? refusal(test)
    : profile === "asyncSourceIndirect" ? indirect(test)
    : sourceObject(test);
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
