import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/nan-for-timeout-agent.js",{"sha256":"411e4960cf092b6c2ec1d5518283c5177e1d3e51430c6c6d96641bcc9100561e","child":"44ca57284a1910cc1d3c7dcf2a9d2310cf487a87294bf62e91e310432dde9c6e","kind":"nan64","profile":"asyncAtomicRace","probes":4}],
  ["test/built-ins/Atomics/waitAsync/nan-for-timeout-agent.js",{"sha256":"d6141f3e681173a8f13ea914646002fbf1e0e97ec17ace996cc662ea63285c87","child":"adf02b0748bafdb5be29c9b2c5b43d4c7fdeef0649099b1ea4b895b9a0286f9e","kind":"nan32","profile":"asyncAtomicRace","probes":4}],
]);

export const asyncAtomicRaceFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicRace(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual(row.features,["Atomics.waitAsync","SharedArrayBuffer","TypedArray","Atomics",
    ...(path.includes("/bigint/") ? ["BigInt"] : []),"arrow-function","async-functions"],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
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
  const spec=validateAsyncAtomicRace(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export {helpers};

export function planFor(kind) {
  assert.ok(kind==="nan32" || kind==="nan64",kind);
  const big=kind==="nan64";
  return {big,bytes:big?32:16,zero:big?0n:0,one:big?1n:1};
}
