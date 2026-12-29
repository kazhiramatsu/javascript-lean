import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { helpers } from "./atomic-agent-meta.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/negative-count.js",{"sha256":"fe734b6972c67082995e6140e781449198828b79d0ddb24a51a204b5afd6390e","kind":"negative","profile":"atomicTimeout2023","probes":2,"child":["52223856fb1e3413903fa5fd15a0861d3a1f944516426ff0e6286c14908c5963"]}],
  ["test/built-ins/Atomics/notify/notify-nan.js",{"sha256":"9d022e8e59572cbcd5dc672b3249b9c67407e9007c7e56f4156b4aea2e4857c5","kind":"nan","profile":"atomicTimeout2023","probes":2,"child":["48f5c5ef0a04d0e5b2caef14984905ff6e75e5a0459a73c95703790f209c0c19"]}],
  ["test/built-ins/Atomics/notify/notify-zero.js",{"sha256":"57018cbe3c726eeecbbce24f9b40a3ab5f845372030731b0255adbbbda27c80f","kind":"zero","profile":"atomicTimeout2023","probes":4,"child":["a8992e52679b123c6ed10974be7d914f30c5aa3c6c168df83102e349a16a7f5b"]}],
  ["test/built-ins/Atomics/notify/notify-one.js",{"sha256":"3364d4844004ba73efe5036da4fd0cafa1bab5218885946e5b704bd06082dd61","kind":"one","profile":"atomicTimeout2023","probes":4,"child":["a8992e52679b123c6ed10974be7d914f30c5aa3c6c168df83102e349a16a7f5b"]}],
  ["test/built-ins/Atomics/notify/notify-two.js",{"sha256":"03309fe924420caf6fc40817dce1095895470233268502687a2168a27769d9ab","kind":"two","profile":"atomicTimeout2023","probes":4,"child":["b8ba40d008dab4a5cba07eee36dd81894f25b60959db926b0cba2258a2a359db"]}]
]);

export function planFor(spec) {
  const {kind}=spec;
  const count=kind==="one"?1:kind==="two"?2:0;
  const many=["zero","one","two"].includes(kind);
  const arg=kind==="negative"?-1:kind==="nan"?NaN:count;
  const caption=many?
    "Atomics.notify(i32a, "+(count?"0":"WAIT_INDEX")+", NOTIFYCOUNT) returns the value of `NOTIFYCOUNT`":
    "Atomics.notify(i32a, 0, "+arg+") returns 0";
  return {count,agents:many?3:1,arg,caption,nap:kind!=="negative"};
}

export function validateAtomicTimeout2023(row,profile) {
  const {path}=row,spec=cases.get(path);
  assert.ok(spec && profile===spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  const {agents}=planFor(spec);
  assert.equal(spec.child.length,1,path);
  assert.equal(spec.probes,agents+1,path);
  const features=["Atomics","SharedArrayBuffer","TypedArray"];
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,features,[],["sloppy","strict"],["atomicsHelper.js"],
     ["assert.js","sta.js","atomicsHelper.js"]],path);
  return spec;
}

export function identifyChild(path,id,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.ok(Number.isInteger(id) && id>=0 && id<planFor(spec).agents,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child[0],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicTimeout2023(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const name of row.harness) {
    const digest=helpers.get(name);
    assert.ok(digest,name);
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}
