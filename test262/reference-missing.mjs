import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/property-accessors/S11.2.1_A2.js",{"sha256":"94528d19f51f57707dbada7587e00ae12fabe7ac7bd0445393886a5fc39d56cd","profile":"referenceMissing","kind":"property","probes":0}],
  ["test/language/types/reference/8.7.2-1-s.js",{"sha256":"560bd5efe4a1a9eb22fd5976bbfc726594b380444967adba0e2ae73eadcaa71c","profile":"referenceMissingStrict","kind":"dynamic","probes":1,"dynamic":true}],
  ["test/language/types/reference/8.7.2-3-a-1gs.js",{"sha256":"e0b3dc1a7658432fe04a1bf32241908ce3bfbc2befc236bd63fc39b67852d4cc","profile":"referenceMissingStrict","kind":"direct","probes":1}],
  ["test/language/types/reference/8.7.2-3-a-2gs.js",{"sha256":"81f93a283107f244192f4a92d5f6fc639d2dfc062d12d5fb95133292ef9d7fcd","profile":"referenceMissingStrict","kind":"earlier","probes":1}],
  ["test/language/expressions/typeof/get-value-ref-err.js",{"sha256":"9decfe11fe687e373f5bfe9a68b19f5799dd9164f8efa15241b60776caf09847","profile":"referenceMissing","kind":"typeof","probes":1}],
]);

const profiles = new Map([
  ["referenceMissing",{flags:[],modes:["sloppy","strict"]}],
  ["referenceMissingStrict",{flags:["onlyStrict"],modes:["strict"]}]
]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function unchanged(ctx,path) {
  for (const name of ["b","_8_7_2_1","object","x","e"]) {
    assert.equal(Reflect.has(ctx,name),false,path);
  }
}

// A second, authenticated realm records both instanceof checks in the
// catch blocks and delegates to the original intrinsic with its receiver.
function catches(ctx,path) {
  const ErrorClass = ctx.ReferenceError;
  const proto = ErrorClass.prototype;
  const test = ErrorClass[Symbol.hasInstance];
  const seen = [];
  const done = noFailure(ctx,path);
  unchanged(ctx,path);
  Object.defineProperty(ErrorClass,Symbol.hasInstance,{value(value) {
    assert.equal(this,ErrorClass,path);
    assert.equal(arguments.length,1,path);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    const result = Reflect.apply(test,this,[value]);
    assert.equal(result,true,path);
    seen.push(value);
    return result;
  }});
  return result => {
    done();
    assert.equal(result,undefined,path);
    assert.equal(seen.length,2,path);
    assert.notEqual(seen[0],seen[1],path);
    unchanged(ctx,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  unchanged(ctx,path);
  const deliberate = spec.kind === "earlier";
  // Preserve the actual Test262Error identity in assert.throws.
  const finish = deliberate ? () => {} : noFailure(ctx,path);
  const error = deliberate ? ctx.Test262Error : ctx.ReferenceError;
  const probes = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    finish();
    unchanged(ctx,path);
    if (spec.kind === "property") {
      trace(row,mode,spec,source,t => catches(t,path));
    } else {
      probes.throws(error);
    }
    probes.finish(spec.probes);
  };
}

export const referenceMissing = makeObserver(select(cases,"referenceMissing"),monitor);
export const referenceMissingStrict = makeObserver(select(cases,"referenceMissingStrict"),monitor);
