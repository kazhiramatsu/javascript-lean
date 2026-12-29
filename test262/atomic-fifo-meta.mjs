import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/notify-in-order-one-time.js",{"sha256":"9cdc624fc8932d14b137b5daf34bf27efedce16fb53a0f4ef94fcdd0f26af989","kind":"first","profile":"atomicFifo","probes":7,"child":["7f87b3bead13545ae4ccaebcca924c062f2d9cea65ecfb47fda723351a47d883","322dbf54e4c03e6b81c611d7efb06eabf1b99275f55a7634939b6048766e2bfa","22d83293d973c602010ccb2b0710925eface696f4d2fada5dfd5d4e7baffa0cb"]}],
  ["test/built-ins/Atomics/notify/notify-in-order.js",{"sha256":"9cdc624fc8932d14b137b5daf34bf27efedce16fb53a0f4ef94fcdd0f26af989","kind":"second","profile":"atomicFifo","probes":7,"child":["7f87b3bead13545ae4ccaebcca924c062f2d9cea65ecfb47fda723351a47d883","322dbf54e4c03e6b81c611d7efb06eabf1b99275f55a7634939b6048766e2bfa","22d83293d973c602010ccb2b0710925eface696f4d2fada5dfd5d4e7baffa0cb"]}],
  ["test/built-ins/Atomics/wait/bigint/waiterlist-order-of-operations-is-fifo.js",{"sha256":"bfa8cc8764efee31ea7bda7f25755853e5fbf3b109ddc72650e65c53058b3f88","kind":"big","profile":"atomicFifo","probes":9,"child":["9ef72c899ff3a9e0a5bc284a0f126dfd0fbbdbbc9d3b8c40bf7e1b6d9150a550","cc562a6a05878b0aad826d215b3e7824ff9d3d5942797717921b2152a9360939","45d585a2d80a0085ed6b31d14bcca15355f3456dc80faf7930a5369e19ca0ee9"]}],
  ["test/built-ins/Atomics/wait/waiterlist-order-of-operations-is-fifo.js",{"sha256":"6503e1b20e4c55d661c165020ee7b83a3cd35326fed0211358df41b67b2adda1","kind":"int","profile":"atomicFifo","probes":9,"child":["dec831abd4f3364b7686eb81b257e2fe338505d15312587f91d068f4ac6f441c","773b8eb9311aa1d5afb34e6ad81a9ac3492c7fb0add9cf3ccb1b4c65dfc5d4f8","cfa606d8b99493f2272fe6a8cf4dc537f67c8d1c812914f2bd2396b22be06c64"]}],
]);

export {helpers};
export function atomicFifoProfile(profile) { return profile==="atomicFifo"; }

export const atomicFifoFor = path => cases.get(path)?.profile;

export function validateAtomicFifo(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual(row.features,["Atomics",...(path.includes("/bigint/") ? ["BigInt"] : []),
    "SharedArrayBuffer","TypedArray"],path);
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
  const spec=validateAtomicFifo(row,profile);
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
  assert.ok(["first","second","big","int"].includes(kind));
  const spin=kind==="first" || kind==="second",big=kind==="big";
  const width=spin?5:4,bytes=width*(big?8:4);
  return {spin,big,width,bytes,name:big?"i64a":"i32a",running:spin?4:1,
    zero:big?0n:0,one:big?1n:1,total:big?3n:3};
}
