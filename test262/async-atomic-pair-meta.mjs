import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/undefined-for-timeout-agent.js",{"sha256":"2226dc7d3f6dad822b27d5fc303bd6b4c75b1ec0889fb1d3b7886a6989d55991","child":["2e3b1b04d43da03a93475fef44ae4b0017754ad0d659f230c732aac5d6812da3","1874115cdc1ceba353c98e03a2a9b5aaf4712c75cc6e12817bd80949d92a777f"],"kind":"timeout64","profile":"asyncAtomicPair","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/undefined-index-defaults-to-zero-agent.js",{"sha256":"eab92b14fb38321dd21db6452a86471ae13e95fc474e584ef5c328012fc30d19","child":["baca298a3e252cad01e2074215e3426ca3933041ef60f09f26371dc70b9c5c5e","4d2370b8e5acc5ee6a498e33a366784dfd248c4688c34b355efa9aea8ab62e72"],"kind":"index64","profile":"asyncAtomicPair","probes":5}],
  ["test/built-ins/Atomics/waitAsync/undefined-for-timeout-agent.js",{"sha256":"59c6c3a17e80b63f33f56601df765b50b89922848c0d6ead86cadab620e346d1","child":["691520d243701abcd931850cfb45b35e4de8d1023a601213e3c1ef4d404e2537","344f3823ab626a002c500177509af035c0c3cef6efc2db0462f48fe45894b76b"],"kind":"timeout32","profile":"asyncAtomicPair","probes":5}],
  ["test/built-ins/Atomics/waitAsync/undefined-index-defaults-to-zero-agent.js",{"sha256":"d6769f65448f8524a28bc3800d9e38e80490a6e11a03928c43780c67ab0b7c6b","child":["194ae3227760ae381cd98b57ac42473e23426e3796b7a2fb736445ce5fc5d8f6","5039fb237b0c312f014b21e9df9140c170a2de38a8fd3c0341cf002356988d91"],"kind":"index32","profile":"asyncAtomicPair","probes":5}],
]);

export const asyncAtomicPairFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicPair(row,profile) {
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
  const spec=validateAsyncAtomicPair(row,profile);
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
  assert.ok(/^(?:timeout|index)(?:32|64)$/.test(kind),kind);
  const big=kind.endsWith("64");
  const index=kind.startsWith("index");
  return {big,bytes:big?32:16,zero:big?0n:0,one:big?1n:1,two:big?2n:2,index};
}
