import assert from "node:assert/strict";
import { helpers as base } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

export const helpers=new Map([...base,
  ["asyncHelpers.js","9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"]]);

const cases=new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/good-views.js",{"sha256":"84c0d26689562a384e7bb45b9417f41006fd8e47cdc0a928e46120071d20f33e","child":"9c4fd342d9e2a0ce65226092b1bde85d95ee1c7ba382fc73450160438a6d1279","profile":"asyncAtomicBoundary","kind":"big","probes":4}],
  ["test/built-ins/Atomics/waitAsync/good-views.js",{"sha256":"ab438c5708e9ad8634d457b08db042f753f0cb792cdc6ecdc92239b9e6d384b8","child":"b23c37cde3d3ae011fe8b50a956de087a84ffaf25dd128668f6af768e2396a04","profile":"asyncAtomicBoundary","kind":"small","probes":4}],
]);

export const asyncAtomicBoundaryFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicBoundary(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["atomicsHelper.js","asyncHelpers.js"],[...helpers.keys()]],path);
  return spec;
}

export function identifyChild(path,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child,path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAsyncAtomicBoundary(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export const reports = Object.freeze([
  "A timed-out",
  "B not-equal",
  "C not-equal,not-equal,not-equal,not-equal,not-equal",
]);
