import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { scripts } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/call/tco-call-args.js",{"sha256":"a04125ba26381cfe00cdd5cccb4c0b511267742629d19e2dc4c75efbc4deba1c","profile":"callTailStrict","kind":"factory","probes":1}],
  ["test/language/expressions/call/tco-member-args.js",{"sha256":"f5c5906b1c713cdd22560c7872438fe2c7119011d6a96cf47675ce1ca26a92e0","profile":"callTailStrict","kind":"self","probes":1}],
  ["test/language/expressions/call/tco-non-eval-function-dynamic.js",{"sha256":"8d381595908fa414b6aaa027f3386bf922220738e1902b16037f08f836b1c803","profile":"callTailSloppy","kind":"dynamic","probes":1,"dynamic":true}],
  ["test/language/expressions/call/tco-non-eval-function.js",{"sha256":"d87d82ebfe86486a7b96a1fec941feb15f6a106ee21014576d1c8e5829c66e4c","profile":"callTailSloppy","kind":"variable","probes":1}],
  ["test/language/expressions/call/tco-non-eval-global.js",{"sha256":"f94189f89e34ede682bb5745abb28cb8dd75b60e1d5011037bfbc49b737d1cce","profile":"callTailSloppy","kind":"global","probes":1}],
  ["test/language/expressions/call/tco-non-eval-with.js",{"sha256":"d50ebf30dfa315ea5ba57fe555176a0ecbd393fe4515fcaf7ae52e8f256eebec","profile":"callTailSloppy","kind":"viaWith","probes":1}],
]);

const helper = "tcoHelper.js";
const helpers = new Map([...scripts,[helper,
  "a533b07378e41044c98199e250e1c78a28610a783ad0814cb467e9ea2f5de8fa"]]);

export const callTailProfiles = Object.freeze(["callTailStrict","callTailSloppy"]);
export const callTailProfile = profile => callTailProfiles.includes(profile);
export const callTailPath = path => cases.has(path);
export const callTailPaths = profile => [...cases.keys()].filter(path => cases.get(path).profile === profile);
export const callTailProfileFor = path => cases.get(path)?.profile;

export function validateCallTail(row,profile) {
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec && spec.profile === profile && callTailProfile(profile),path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  const strict = profile === "callTailStrict";
  assert.deepEqual(row.flags,[strict ? "onlyStrict" : "noStrict"],path);
  assert.deepEqual(row.modes,[strict ? "strict" : "sloppy"],path);
  assert.deepEqual(row.features,["tail-call-optimization"],path);
  assert.deepEqual(row.includes,[helper],path);
  assert.deepEqual(row.harness,[...helpers.keys()],path);
}

function globals(ctx,kind,original,count,path) {
  expectData(path,ctx,"$MAX_ITERATIONS",100000,true,true,false);
  expectData(path,ctx,"callCount",count,true,true,false);
  for (const key of ["n","getF"]) assert.ok(!Object.hasOwn(ctx,key),path);
  if (kind === "global" || kind === "viaWith") {
    assert.equal(typeof ctx.f,"function",path);
    assert.equal(Object.getPrototypeOf(ctx.f),original.functionProto,path);
    assert.equal(ctx.f.name,"f",path);
    assert.equal(ctx.f.length,1,path);
    assert.notEqual(ctx.f,original.eval,path);
    expectData(path,ctx,"f",ctx.f,true,true,false);
  } else {
    assert.ok(!Object.hasOwn(ctx,"f"),path);
  }
  expectData(path,ctx,"eval",kind === "global" ? ctx.f : original.eval,true,false,true);
  if (kind === "viaWith") {
    expectData(path,ctx,"scope",ctx.scope,true,true,false);
    assert.equal(Object.getPrototypeOf(ctx.scope),original.objectProto,path);
    assert.deepEqual(Reflect.ownKeys(ctx.scope),["eval"],path);
    expectData(path,ctx.scope,"eval",ctx.f,true,true,true);
  } else {
    assert.ok(!Object.hasOwn(ctx,"scope"),path);
  }
}

export function classifyCallTail({row,source,profile},harness) {
  validateCallTail(row,profile);
  const {path} = row;
  const spec = cases.get(path);
  assert.equal(sha256(source),spec.sha256,path);
  const sources = [];
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",path);
    assert.equal(sha256(text),digest,path);
    sources.push([name,text]);
  }
  const ctx = scriptContext({codeGeneration:{strings:spec.dynamic === true,wasm:false}});
  const original = {
    eval:ctx.eval, range:ctx.RangeError, rangeProto:ctx.RangeError.prototype,
    functionProto:ctx.Function.prototype, objectProto:ctx.Object.prototype
  };
  for (const [name,text] of sources) {
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  expectData(path,ctx,"$MAX_ITERATIONS",100000,true,true,false);
  assert.equal(ctx.eval,original.eval,path);
  for (const name of ["f","scope","getF","n","callCount"]) assert.ok(!Object.hasOwn(ctx,name),path);
  const probes = literalProbes(ctx,path);
  const pre = profile === "callTailStrict" ? '"use strict";\n' : "";
  const test = new Script(pre + source,{filename:path});
  let result;
  try {
    result = test.runInContext(ctx,{timeout:1000});
  } catch (err) {
    if (typeof err !== "object" || err === null || Object.getPrototypeOf(err) !== original.rangeProto ||
        err.constructor !== original.range || err.name !== "RangeError" ||
        Object.getOwnPropertyDescriptor(err,"message")?.value !== "Maximum call stack size exceeded") {
      throw err;
    }
    globals(ctx,spec.kind,original,0,path);
    probes.finish(0);
    return "stack-limit";
  }
  assert.equal(result,undefined,path);
  globals(ctx,spec.kind,original,1,path);
  probes.same(1);
  probes.finish(spec.probes);
  return "completed";
}

export function observeCallTail(task,harness) {
  assert.equal(classifyCallTail(task,harness),"completed",task.row.path);
  return 1;
}

export function observeCallTailDifference(task,harness) {
  assert.equal(classifyCallTail(task,harness),"stack-limit",task.row.path);
  return 1;
}
