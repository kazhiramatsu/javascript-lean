import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/was-woken-before-timeout.js",{"sha256":"cebd542ded9216b2fccfcf194824085047da4b3621fb62dc33b4cbfd67a181b8","child":"c44c81c577890c62fc833ca60a3948228585504d1bd5c74092b6bb88f0b134e0","kind":"big64","profile":"asyncAtomicWoken","probes":7}],
  ["test/built-ins/Atomics/waitAsync/was-woken-before-timeout.js",{"sha256":"3a3afa12908478f59ab8d63fb01eb22480499bd30868b6d00e3e711930089ee1","child":"e871d97c449bcde78875e880cb001e32cb1cf0260b2c78d5c7088ce4e4b2b1c9","kind":"int32","profile":"asyncAtomicWoken","probes":6}],
]);

export const asyncAtomicWokenFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicWoken(row,profile) {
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
  const spec=validateAsyncAtomicWoken(row,profile);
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
  assert.ok(kind==="int32" || kind==="big64",kind);
  const big=kind==="big64";
  return {big,bytes:big?32:16,zero:big?0n:0,one:big?1n:1};
}
