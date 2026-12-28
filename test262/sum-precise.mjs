// ES2026 §21.3.2.34. The primary Node build does not expose this method.
// Distinguish an absent function from a function with incorrect metadata.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

const root = "test/built-ins/Math/sumPrecise/";
const descriptors = new Map([
  [root+"length.js", ["5409dc624369530e5789aa296420a9c4c03db0bc28b07380766c18e59d855720","length"]],
  [root+"name.js", ["f0bffa4290adeb3eaa170adfc78514e052977186ea88a79622ab774a59ef3ce7","name"]],
  [root+"prop-desc.js", ["0db0ea15d3ca373e89212a067ccbd9557055413b5f016fc972fed1b288c316de","sumPrecise"]],
]);
export const sumPaths = Object.freeze([...descriptors.keys()]);
export const sumPath = path => descriptors.has(path);
export const sumObservation = path => descriptors.get(path)?.[1] === "sumPrecise"
  ? "Test262Error checking the absent own property" : "TypeError inspecting undefined";

export function validateSum(row) {
  assert.ok(sumPath(row.path),row.path);
  assert.equal(row.sha256,descriptors.get(row.path)[0],row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Math.sumPrecise"],["propertyHelper.js"],
      ["assert.js","sta.js","propertyHelper.js"],["sloppy","strict"]],row.path);
}

export function sumFailure(ctx,run,key) {
  const {math,type,fail} = new Script("({math:Math,type:TypeError,fail:Test262Error})")
    .runInContext(ctx,{timeout:1000});
  assert.equal(Reflect.has(math,"sumPrecise"),false);
  const field = key === "sumPrecise";
  const message = field ? "sumPrecise should be an own property" :
    "Cannot convert undefined or null to object";
  const ctor = field ? fail : type;
  assert.throws(run,e => Object.getPrototypeOf(e) === ctor.prototype && e.message === message);
  assert.equal(Reflect.has(math,"sumPrecise"),false);
}

export function observeSum(row,source,fresh) {
  validateSum(row);
  assert.equal(sha256(source),row.sha256,row.path);
  const key = descriptors.get(row.path)[1];
  for (const mode of row.modes) {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{filename:row.path});
    const ctx = fresh();
    sumFailure(ctx,() => script.runInContext(ctx,{timeout:1000}),key);
    const other = fresh();
    assert.notEqual(ctx,other,row.path);
    const math = new Script("Math").runInContext(other,{timeout:1000});
    const seen = [];
    other.verifyProperty = new Proxy(other.verifyProperty,{
      apply(fn,self,args) {
        seen.push([args.length,args[0] === (key === "sumPrecise" ? math : undefined),args[1]]);
        return Reflect.apply(fn,self,args);
      }
    });
    sumFailure(other,() => script.runInContext(other,{timeout:1000}),key);
    assert.deepEqual(seen,[[3,true,key]],row.path);
  }
  return row.modes.length;
}
