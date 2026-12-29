import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { helpers } from "./atomic-agent-meta.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/notify/bigint/notify-all-on-loc.js",{"sha256":"442a9e3af420e81107defd515e5bfe539a7a5a133e61797fad9a640e93439b3d","kind":"big","profile":"atomicWatch2023","probes":6,"child":["67eed6f68de2b3a8903465b6ec42812a726147ffa00c9635e6abaafc0eab8519","6c8e8faee251616641e7d2c5ccc68438ec5a68f9a3b0cea90b99809f7609fae1"]}],
  ["test/built-ins/Atomics/notify/notify-all-on-loc.js",{"sha256":"f2f60a1f70c6f6c47d28ad602418889b81586b4d4c1f06e8c09e063c4e510844","kind":"small","profile":"atomicWatch2023","probes":6,"child":["b5d7e887a62ba74ba7a1489757847b4330b3034345d697b7c0f13e0968ae9d07","d18301dbea1c81770528681cc5ffdb246953585d2a7c5f82bec7dea76c8a27fc"]}]
]);

export function planFor(spec) {
  assert.ok(spec.kind==="big" || spec.kind==="small");
  const big=spec.kind==="big";
  const name=big?"i64a":"i32a";
  const caption="Atomics.notify("+name+", WAIT_INDEX) returns the value of `NUMAGENT`";
  return {name,big,bytes:big?32:16,zero:big?0n:0,one:big?1n:1,four:big?4n:4,caption};
}

export function validateAtomicWatch2023(row,profile) {
  const {path}=row,spec=cases.get(path);
  assert.ok(spec && profile===spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  const {big}=planFor(spec);
  assert.equal(path.includes("/bigint/"),big,path);
  assert.equal(spec.child.length,2,path);
  assert.equal(spec.probes,6,path);
  const features=["Atomics",...(big?["BigInt"]:[]),"SharedArrayBuffer","TypedArray"];
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,features,[],["sloppy","strict"],["atomicsHelper.js"],
     ["assert.js","sta.js","atomicsHelper.js"]],path);
  return spec;
}

export function identifyChild(path,id,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.ok(Number.isInteger(id) && id>=0 && id<4,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child[id===3?1:0],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicWatch2023(row,profile);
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
