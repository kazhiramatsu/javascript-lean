import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { scripts } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/coalesce/tco-pos-null.js",{"sha256":"ec25ce2e585ccff5748b586fd0cb859676af661166df79f49f083b75ab381488","kind":"expressions/coalesce/tco-pos-null","probes":1,"profile":"tailPositionStrict","coalesce":true}],
  ["test/language/expressions/coalesce/tco-pos-undefined.js",{"sha256":"90a3513b5d172dc2bd1647bfeae90a76a2209b9dd7f83b37c77cc8bf498603db","kind":"expressions/coalesce/tco-pos-undefined","probes":1,"profile":"tailPositionStrict","coalesce":true}],
  ["test/language/expressions/comma/tco-final.js",{"sha256":"ad5c41d008c24b433a9be4489e5e9888b3c9a69f27539d6444332be8f03d859b","kind":"expressions/comma/tco-final","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/expressions/conditional/tco-cond.js",{"sha256":"5ca1caa264d3fbef2b1b844f4201a4ac6c2599897f1c853d2a4b218404e2761e","kind":"expressions/conditional/tco-cond","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/expressions/conditional/tco-pos.js",{"sha256":"4717bece39ece1fa2e056a30c2c3175c4edc552ac66b05cc566c44b0462ecdf2","kind":"expressions/conditional/tco-pos","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/expressions/logical-and/tco-right.js",{"sha256":"971472283c0153d196ed105ea9d6285795f2032271b79b83b295f962f574fb1c","kind":"expressions/logical-and/tco-right","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/expressions/logical-or/tco-right.js",{"sha256":"30bf012e2f570d2444fbaac622cc1a09d6bab0ff8bbba7c89cfed61ed492ce5f","kind":"expressions/logical-or/tco-right","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/expressions/tco-pos.js",{"sha256":"3a2458bbe7ba51c959cceaa9f8bb0ed405ff6af49f82d8b33a9169cf2b310d69","kind":"expressions/tco-pos","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/block/tco-stmt-list.js",{"sha256":"c8e39129a3afa082f8e9f9cc02c2589fdb793bc65db8956d63bbde572feacc71","kind":"statements/block/tco-stmt-list","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/block/tco-stmt.js",{"sha256":"6e9f597ed517e7f07093ea33bb0a4ab23e0f892560d976a956453da3eb9bca57","kind":"statements/block/tco-stmt","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/do-while/tco-body.js",{"sha256":"74510b776bd6fb8b2017a27957d59feed042b2e15ca2d7c81a582bd4d49f21f3","kind":"statements/do-while/tco-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/for/tco-const-body.js",{"sha256":"d22fda7260a7363867ddbe0e9b29bb98620de18c32f63b3beec61deb63279dd1","kind":"statements/for/tco-const-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/for/tco-let-body.js",{"sha256":"b1e4a89d645834615917fc924848102f86df46869469c2f1ff261ceef43e965f","kind":"statements/for/tco-let-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/for/tco-lhs-body.js",{"sha256":"758cedf99040ad22c1c378d9b42b5a42e74d8f4b26d457407fefd496fce8ac27","kind":"statements/for/tco-lhs-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/for/tco-var-body.js",{"sha256":"deff41d9b7dc853eb7fd50e8f0d66cc3d0e6ea2bcfa3ff1034e18bbc949cde5b","kind":"statements/for/tco-var-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/if/tco-else-body.js",{"sha256":"17905990e63fcbfd6f1c21e24d0ec39a198cee81f09d140f5acfcad708fc6f69","kind":"statements/if/tco-else-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/if/tco-if-body.js",{"sha256":"b44f4ea8fe590b288f470ba5fb1ee190ad92f257cc794363576d8af5582212c5","kind":"statements/if/tco-if-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/labeled/tco.js",{"sha256":"4ca51aafb58e6f5cc080dcdd7d454c254d5735940fc26be5ed7a6ae388c6a4fe","kind":"statements/labeled/tco","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/return/tco.js",{"sha256":"3c56e14821e27fc32aad4735ebd29e9015f3904c793fa8dc5cc34c35498f205f","kind":"statements/return/tco","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/switch/tco-case-body-dflt.js",{"sha256":"92e9db0365a24bd49f5b92e35e1935a1f8418f8b10a09c1faa4ee424243ab75c","kind":"statements/switch/tco-case-body-dflt","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/switch/tco-case-body.js",{"sha256":"13cb16d7a0243f518f26fb6447befdf5667fd7943312b9e8140f1a72301de90a","kind":"statements/switch/tco-case-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/switch/tco-dftl-body.js",{"sha256":"9a54b1ef1826ae9fecfef18cd2523ffacc5665bc9dfe6158d52003230bd09076","kind":"statements/switch/tco-dftl-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/try/tco-catch-finally.js",{"sha256":"034586cd465886510da019be9203a3d4311ebbeefd42e9c79d6feea1484ead94","kind":"statements/try/tco-catch-finally","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/try/tco-catch.js",{"sha256":"ef970699ded1887477f104fadd5f58fee7abe0400439fce21f5bbdedec166608","kind":"statements/try/tco-catch","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/try/tco-finally.js",{"sha256":"232683deafdbe82d70bbbe4785f96654197d9dae51dfcd5373dc909c53ba3583","kind":"statements/try/tco-finally","probes":1,"profile":"tailPositionStrict","coalesce":false}],
  ["test/language/statements/while/tco-body.js",{"sha256":"bac841d78bdf62d7228a7e2e70f3b129dbf4380767b65ecb4efb131e4a4c4c55","kind":"statements/while/tco-body","probes":1,"profile":"tailPositionStrict","coalesce":false}],
]);

const helper = "tcoHelper.js";
const helpers = new Map([...scripts,[helper,
  "a533b07378e41044c98199e250e1c78a28610a783ad0814cb467e9ea2f5de8fa"]]);

export const tailPositionProfiles = Object.freeze(["tailPositionStrict"]);
export const tailPositionProfile = profile => tailPositionProfiles.includes(profile);
export const tailPositionPath = path => cases.has(path);
export const tailPositionPaths = profile => [...cases.keys()].filter(path => cases.get(path).profile === profile);
export const tailPositionProfileFor = path => cases.get(path)?.profile;

export function validateTailPosition(row,profile) {
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec && spec.profile === profile && tailPositionProfile(profile),path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.flags,["onlyStrict"],path);
  assert.deepEqual(row.modes,["strict"],path);
  assert.deepEqual(row.features,spec.coalesce ?
    ["tail-call-optimization","coalesce-expression"] : ["tail-call-optimization"],path);
  assert.deepEqual(row.includes,[helper],path);
  assert.deepEqual(row.harness,[...helpers.keys()],path);
}

const locals = ["f","n","err","x"];

function globals(ctx,original,count,path) {
  expectData(path,ctx,"$MAX_ITERATIONS",100000,true,true,false);
  expectData(path,ctx,"callCount",count,true,true,false);
  for (const key of locals) assert.ok(!Object.hasOwn(ctx,key),path);
  assert.equal(ctx.eval,original.eval,path);
  assert.equal(ctx.RangeError,original.range,path);
}

export function classifyTailPosition({row,source,profile},harness) {
  validateTailPosition(row,profile);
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
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const original = {
    eval:ctx.eval, range:ctx.RangeError, rangeProto:ctx.RangeError.prototype
  };
  for (const [name,text] of sources) {
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  expectData(path,ctx,"$MAX_ITERATIONS",100000,true,true,false);
  assert.equal(ctx.eval,original.eval,path);
  for (const name of [...locals,"callCount"]) assert.ok(!Object.hasOwn(ctx,name),path);
  const probes = literalProbes(ctx,path);
  const test = new Script('"use strict";\n' + source,{filename:path});
  let result;
  try {
    result = test.runInContext(ctx,{timeout:1000});
  } catch (err) {
    if (typeof err !== "object" || err === null || Object.getPrototypeOf(err) !== original.rangeProto ||
        err.constructor !== original.range || err.name !== "RangeError" ||
        Object.getOwnPropertyDescriptor(err,"message")?.value !== "Maximum call stack size exceeded") {
      throw err;
    }
    globals(ctx,original,0,path);
    probes.finish(0);
    return "stack-limit";
  }
  assert.equal(result,undefined,path);
  globals(ctx,original,1,path);
  probes.same(1);
  probes.finish(spec.probes);
  return "completed";
}

export function observeTailPosition(task,harness) {
  assert.equal(classifyTailPosition(task,harness),"completed",task.row.path);
  return 1;
}

export function observeTailPositionDifference(task,harness) {
  assert.equal(classifyTailPosition(task,harness),"stack-limit",task.row.path);
  return 1;
}
