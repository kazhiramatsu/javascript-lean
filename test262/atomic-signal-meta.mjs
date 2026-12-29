import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/notify-renotify-noop.js",{"sha256":"e69b68f7240ff876c28b5ed4130a54830eaf6e02e665db6c87e0b7c1a1cbafdb","kind":"renotify","profile":"atomicSignal","probes":3,"child":["52223856fb1e3413903fa5fd15a0861d3a1f944516426ff0e6286c14908c5963"]}],
  ["test/built-ins/Atomics/wait/bigint/was-woken-before-timeout.js",{"sha256":"f7af53430000b4c57d0e50314cf9f1a5c68f3f9f40f9d0da26fdeb40651cd11e","kind":"big","profile":"atomicSignal","probes":3,"child":["1f15fd34b7555162865c444cddbd5b2a94ceedaa4fc385097a6f878304b6415c"]}],
  ["test/built-ins/Atomics/wait/undefined-index-defaults-to-zero.js",{"sha256":"c0b85d26b9e50ee0c309d55d90f4a30a06ebd7139a57197e55b7c0ecec9a95fb","kind":"absent","profile":"atomicSignal","probes":3,"child":["5f4d63a1dad11318aeacc592c644508076301505f14cc572c1bffc47b46cf112"]}],
  ["test/built-ins/Atomics/wait/was-woken-before-timeout.js",{"sha256":"d97f474e3fe55e36d6475ef88653ce4e4b203e638d2f28f5547f9c2b30784d2a","kind":"elapsed","profile":"atomicSignal","probes":3,"child":["b2adeb643435b5fd88761c740a9810c973e4172a61414fa0c173ba13d114ef10"]}],
]);
export {helpers};
export function atomicSignalProfile(profile) { return profile==="atomicSignal"; }

export const atomicSignalFor = path => cases.get(path)?.profile;

export function validateAtomicSignal(row,profile) {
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
  const spec=validateAtomicSignal(row,profile);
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
  assert.ok(["renotify","absent","elapsed","big"].includes(kind));
  const big=kind==="big",clock=big||kind==="elapsed";
  const width=kind==="renotify"?2:4;
  return {kind,big,clock,width,bytes:width*(big?8:4),timeout:clock?10000:1000,
    name:big?"i64a":"i32a",zero:big?0n:0,one:big?1n:1};
}
