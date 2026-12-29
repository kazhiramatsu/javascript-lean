import assert from "node:assert/strict";
import { createHash } from "node:crypto";

const profileName="atomicPermit";
const plans=new Map([
  ["test/built-ins/Atomics/wait/bigint/cannot-suspend-throws.js",{"sha256":"a50c3ea8b091595cec16dd1e08a5638377f89ee12059daaebecebd1b57fa45b7","big":true,"features":["Atomics","BigInt","SharedArrayBuffer","TypedArray"]}],
  ["test/built-ins/Atomics/wait/cannot-suspend-throws.js",{"sha256":"d221d4db2404e7cd482c2e985a34e0a739c91cb9bd9ed5169fcc4fdfba5a1499","big":false,"features":["Atomics","SharedArrayBuffer","TypedArray"]}]
]);
const digests=new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"]
]);
function digest(body) {
  assert.equal(typeof body,"string");
  assert.equal(body.isWellFormed(),true,"Invalid UTF-16 input");
  return createHash("sha256").update(body,"utf8").digest("hex");
}

export function atomicPermitFor(path) {
  return plans.has(path)?profileName:undefined;
}
export function usesAtomicPermit(row,profile) {
  return profile===profileName || plans.has(row.path);
}
export function atomicPermitMetadata(row,profile) {
  assert.equal(profile,profileName,"Incorrect nonblocking profile");
  const spec=plans.get(row.path);
  assert.ok(spec,"Unregistered nonblocking path");
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.section,row.phase,row.type,row.flags,row.features,
      row.modes,row.includes,row.harness],
    ["built-ins","positive",null,["CanBlockIsFalse"],spec.features,
      ["sloppy","strict"],[],[...digests.keys()]],row.path);
  return {big:spec.big};
}

export function validateAtomicPermit(packet) {
  if (packet.action==="probe") {
    assert.deepEqual(packet,{action:"probe"});
    return null;
  }
  assert.equal(packet.action,"run");
  const {row,source,profile,mode,files}=packet;
  const {big}=atomicPermitMetadata(row,profile);
  assert.ok(row.modes.includes(mode),"Unregistered nonblocking mode");
  assert.equal(digest(source),row.sha256,"Unrecognized nonblocking source");
  assert.ok(Array.isArray(files));
  assert.deepEqual(files.map(pair=>{
    assert.ok(Array.isArray(pair) && pair.length===2);
    return pair[0];
  }),row.harness);
  for (const [name,body] of files) assert.equal(digest(body),digests.get(name),name);
  return {big,path:row.path,mode};
}
