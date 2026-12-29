import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/notify-with-no-matching-agents-waiting.js",{"sha256":"85e1c3a5897d64f38b6f271b714cb025ed237267d47ebf9ab332a19b03e1a382","kind":"idle","profile":"atomicRetry","probes":1,"child":["17c1dc8f5d142c50711cf45718681a397040917a0113ee40f95ead31c39ccf00"]}],
  ["test/built-ins/Atomics/notify/undefined-index-defaults-to-zero.js",{"sha256":"9235c0501b3f81cb4b7079ee73e52de6f39f987467d90b79b9c47bb44baf6550","kind":"shared","profile":"atomicRetry","probes":4,"child":["3b2e5f900bdf42a7f63b273b460038a9743990ce0d2adc9e9e284231ab4ab9dd","3b2e5f900bdf42a7f63b273b460038a9743990ce0d2adc9e9e284231ab4ab9dd"]}],
  ["test/built-ins/Atomics/wait/bigint/waiterlist-block-indexedposition-wake.js",{"sha256":"b02f89aa4a6fc7cc8e6f63c7761b95a2cfe08bd2bdb2483e6f9c4c0462975e95","kind":"bigSplit","profile":"atomicRetry","probes":6,"child":["db968a8b9c9b34157e8a8607542728c88ad324a909469da94aaa7f2562b6ec76","7e8ee4c575418eb455fd378857418fffbd58497b5c1fdbdde14fa79fe0202a3e"]}],
  ["test/built-ins/Atomics/wait/waiterlist-block-indexedposition-wake.js",{"sha256":"87e398dbfc8e4022331380d67325a2da98dea734dfed11158ab0e34e0f417ab3","kind":"intSplit","profile":"atomicRetry","probes":6,"child":["057197fb80f05d1193b9322b4b7886f13f34aa5861ff962d1f5e36f4e8ccccb5","545d01acd13f41614e69010e7f10c116235d2dec3ed01c7b10f4f4c6601f9ed2"]}],
]);

export {helpers};
export function atomicRetryProfile(profile) { return profile==="atomicRetry"; }

export const atomicRetryFor = path => cases.get(path)?.profile;

export function validateAtomicRetry(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
  return spec;
}

export function identifyChild(path,index,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(typeof code,"string",path);
  assert.ok(Number.isInteger(index) && index>=0 && index<spec.child.length,path);
  assert.equal(sha256(code),spec.child[index],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicRetry(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export function planFor(kind) {
  assert.ok(["idle","shared","bigSplit","intSplit"].includes(kind));
  const idle=kind==="idle",split=kind.endsWith("Split"),big=kind==="bigSplit";
  const agents=idle?1:2, width=idle?2:split?5:4;
  return {kind,idle,split,big,agents,width,bytes:width*(big?8:4),running:idle?0:split?4:1,
    zero:big?0n:0,one:big?1n:1,total:big?2n:agents};
}
