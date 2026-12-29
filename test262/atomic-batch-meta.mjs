import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/count-defaults-to-infinity-missing.js",{"sha256":"5bc3aee123dafa5dd70ff92a8c73385880a26118e5d110f79d809707225f6a6b","kind":"missing","profile":"atomicBatch","probes":5,"child":["227182caeeb97f66151b39aae83e2e60f34a8b0611bc36ea086dc53cb97fca85","c01e522c318f21bffe49a6b3a7660cf3f83aebccfb767e948776de806de370dc","df7216c23496315b46609a2f7080eb37c332dfc1f9d8fb1318fd476c6c5253e6","3c8a18e08fd3ff00977bc361c1b00b67cfabb359ebc55a22ea60181d8261f488"]}],
  ["test/built-ins/Atomics/notify/count-defaults-to-infinity-undefined.js",{"sha256":"57afbd3a2f85800ee919c038809d605511102f6ee99504f5b833f97cf75c7efb","kind":"explicit","profile":"atomicBatch","probes":5,"child":["227182caeeb97f66151b39aae83e2e60f34a8b0611bc36ea086dc53cb97fca85","c01e522c318f21bffe49a6b3a7660cf3f83aebccfb767e948776de806de370dc","df7216c23496315b46609a2f7080eb37c332dfc1f9d8fb1318fd476c6c5253e6","3c8a18e08fd3ff00977bc361c1b00b67cfabb359ebc55a22ea60181d8261f488"]}],
  ["test/built-ins/Atomics/notify/notify-all.js",{"sha256":"0a68a903a51def1d8869c2c93fb7e3640bf6389f148482e5a4cb8bc42e7926d9","kind":"group","profile":"atomicBatch","probes":4,"child":["07e33bfc925be79b1f7a4106289075e6a585ab4c22e7b15fb2d72c7f6e4154a2","07e33bfc925be79b1f7a4106289075e6a585ab4c22e7b15fb2d72c7f6e4154a2","07e33bfc925be79b1f7a4106289075e6a585ab4c22e7b15fb2d72c7f6e4154a2"]}],
  ["test/built-ins/Atomics/wait/bigint/nan-for-timeout.js",{"sha256":"7109bf013ce44e8e36d88ce1eda639b0f844fee89c04f31cf8356475b6b89021","kind":"nan64","profile":"atomicBatch","probes":2,"child":["83e14dcb05ff883d7d5efa8ef10f85036aea846536b15e989c1576d0531e73da"]}],
  ["test/built-ins/Atomics/wait/nan-for-timeout.js",{"sha256":"efaa0c6981a9a485a0dd40b145fd071f3667d4d7bef28a5c844a22f9bcd1c1d2","kind":"nan32","profile":"atomicBatch","probes":2,"child":["f8d0e42b162ebab2461011e9982dec9b0857f249da4ffe16267871fab0677242"]}],
  ["test/built-ins/Atomics/wait/undefined-for-timeout.js",{"sha256":"0dd3f74bb8ae3b06012e1b1b047fcd1e499943e63829214da4c16fc49df5d589","kind":"mixed","profile":"atomicBatch","probes":3,"child":["7f498fc204fbeee70c22e7995f96d2cc9f099094d7327e8df9e2f67c709b9752","40633a6023e1959ac6a8deb73dc4e55ef62c75ba7c2a507eb3ef4e8addc217ae"]}],
]);

export {helpers};
export function atomicBatchProfile(profile) { return profile==="atomicBatch"; }

export const atomicBatchFor = path => cases.get(path)?.profile;

export function validateAtomicBatch(row,profile) {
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
  const spec=validateAtomicBatch(row,profile);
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
  assert.ok(["missing","explicit","group","mixed","nan64","nan32"].includes(kind));
  const labels=kind==="missing" || kind==="explicit";
  const mixed=kind==="mixed",common=kind==="group";
  const big=kind==="nan64",nan=kind.startsWith("nan");
  const agents=labels?4:common?3:mixed?2:1;
  const running=labels?0:1, location=labels?1:0, width=labels?2:4;
  const name=big?"i64a":"i32a";
  const zero=big?0n:0,one=big?1n:1,total=big?1n:agents;
  const messages=Array.from({length:agents},(_,i)=>
    nan?"ok":common?"A ok":String.fromCharCode(65+i)+" ok");
  const notify=kind==="explicit"?[location,undefined]:mixed?[location,2]:[location];
  const caption={
    missing:"Atomics.notify(i32a, WAIT_INDEX /*, count missing */) returns the value of `NUMAGENT`",
    explicit:"Atomics.notify(i32a, WAIT_INDEX, undefined) returns the value of `NUMAGENT`",
    group:"Atomics.notify(i32a, WAIT_INDEX) returns the value of `NUMAGENT`",
    mixed:"Atomics.notify(i32a, WAIT_INDEX, NOTIFYCOUNT) returns the value of `NOTIFYCOUNT` (2)",
    nan32:"Atomics.notify(i32a, 0) returns 1",
    nan64:"Atomics.notify(i64a, 0) returns 1"
  }[kind];
  return {kind,agents,labels,mixed,common,nan,big,running,location,zero,one,total,
    name,width,bytes:width*(big?8:4),messages,notify,caption};
}
