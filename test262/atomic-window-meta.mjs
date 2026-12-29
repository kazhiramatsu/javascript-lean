import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const path="test/built-ins/Atomics/wait/good-views.js";
const spec={
  "sha256": "7ab45f324e0f668a9d9f3df03c866b0ac32276eb1dfb649d1e5783a88f70bb21",
  "kind": "views",
  "profile": "atomicWindow2023",
  "probes": 7,
  "child": [
    "841a4f310c6cd6690f1972d93a73b2503ec2ad8619a54b33c6fcee8f882609ac"
  ]
};
export const expected=["A timed-out","B not-equal",...Array(5).fill("C not-equal"),"done"];

export function validateAtomicWindow2023(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["Atomics"],[],["sloppy","strict"],["atomicsHelper.js"],
     ["assert.js","sta.js","atomicsHelper.js"]],path);
  return spec;
}

export function identifyChild(file,id,code) {
  assert.equal(file,path);
  assert.equal(id,0,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child[0],path);
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicWindow2023(row,profile);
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
