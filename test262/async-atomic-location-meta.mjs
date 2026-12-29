import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/waiterlist-block-indexedposition-wake.js",{"sha256":"9993cf5b20b66910cf74d67c66422a56ebb932e0396186ef12bbd67959939cb9","child":["a31f5accd9cbeefdb6275ae099e86242442da5c38ab0e257741a8a3515dd1ad4","354fc85f762d89dafe1c10e39ee6f2cb718e60ced6282417f9e67fc5e6abdfdb"],"kind":"location64","profile":"asyncAtomicLocation","probes":8}],
  ["test/built-ins/Atomics/waitAsync/waiterlist-block-indexedposition-wake.js",{"sha256":"8499f5430a873f8b2350932424991fb7c3ecab098c59815670c3ae383f1ba8d6","child":["382e745388c0850062620f53c346d2380c6ad4e83510a64457ca4ca75f7f88af","a4689f5d6ad6bca85fa61286c7e7771286ceed4464614056bcbbc26b16aed385"],"kind":"location32","profile":"asyncAtomicLocation","probes":8}],
]);

export const asyncAtomicLocationFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicLocation(row,profile) {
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

export function identifyChild(path,code,id) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(typeof code,"string",path);
  assert.ok(id===0||id===1,path);
  assert.equal(sha256(code),spec.child[id],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAsyncAtomicLocation(row,profile);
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
  assert.ok(/^location(?:32|64)$/.test(kind),kind);
  const big=kind.endsWith("64");
  return {big,bytes:big?40:20,zero:big?0n:0,one:big?1n:1,two:big?2n:2};
}
