import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { scripts } from "./function-checked.mjs";

export const templateTailProfile = "templateTailStrict";
const tests = new Map([
  [
    "test/language/expressions/tagged-template/tco-call.js",
    "43bf6ad98c060a309bbd630e6bb64ff1d07a211513f7e606b7384612380ddf5c"
  ],
  [
    "test/language/expressions/tagged-template/tco-member.js",
    "2eb3b051c3cd031040fd7c5d3915601daaefa8e2e779276c04af65b506a655f0"
  ]
]);
const helper = "tcoHelper.js";
const helpers = new Map([...scripts, [helper,
  "a533b07378e41044c98199e250e1c78a28610a783ad0814cb467e9ea2f5de8fa"]]);

export const tailPaths = Object.freeze([...tests.keys()]);
export const tailPath = path => tests.has(path);

export function validateTemplateTail(row,profile) {
  assert.equal(profile,templateTailProfile,row.path);
  assert.ok(tailPath(row.path),row.path);
  assert.equal(row.sha256,tests.get(row.path),row.path);
  assert.equal(row.phase,"positive",row.path);
  assert.equal(row.type,null,row.path);
  assert.deepEqual(row.flags,["onlyStrict"],row.path);
  assert.deepEqual(row.features,["tail-call-optimization"],row.path);
  assert.deepEqual(row.modes,["strict"],row.path);
  assert.deepEqual(row.includes,[helper],row.path);
  assert.deepEqual(row.harness,[...helpers.keys()],row.path);
}

function checked(harness,name) {
  const text = harness.get(name);
  assert.equal(typeof text,"string",name);
  assert.equal(sha256(text),helpers.get(name),name);
  return text;
}

// Stage once per isolated Lean build, before starting any parallel batches.
export function stageTailHelper({dir,harness}) {
  const text = checked(harness,helper);
  writeFileSync(join(dir,helper),text);
}

function frame(ctx,path) {
  expectData(path,ctx,"$MAX_ITERATIONS",100000,true,true,false);
  for (const key of ["finished","f","getF"]) assert.ok(!Object.hasOwn(ctx,key),path);
}

// Probe only. Counting an observation requires one of the two exact checks below.
export function classifyTemplateTail({row,source,profile},harness) {
  validateTemplateTail(row,profile);
  const {path} = row;
  assert.equal(sha256(source),tests.get(path),path);
  const sources = [...helpers.keys()].map(name => [name,checked(harness,name)]);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const range = ctx.RangeError;
  const proto = range.prototype;
  for (const [name,text] of sources) {
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  frame(ctx,path);
  const original = new Script('"use strict";\n' + source,{filename:path});
  let value;
  try {
    value = original.runInContext(ctx,{timeout:1000});
  } catch (err) {
    if (typeof err !== "object" || err === null || Object.getPrototypeOf(err) !== proto ||
        err.constructor !== range || err.name !== "RangeError" ||
        Object.getOwnPropertyDescriptor(err,"message")?.value !== "Maximum call stack size exceeded") {
      throw err;
    }
    frame(ctx,path);
    return "stack-limit";
  }
  assert.equal(value,true,path);
  frame(ctx,path);
  return "completed";
}

export function observeTemplateTail(task,harness) {
  assert.equal(classifyTemplateTail(task,harness),"completed",task.row.path);
  return 1;
}

export function observeTailDifference(task,harness) {
  assert.equal(classifyTemplateTail(task,harness),"stack-limit",task.row.path);
  return 1;
}
