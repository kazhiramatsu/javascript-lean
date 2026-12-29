import assert from "node:assert/strict";
import { atomicPermitFor, atomicPermitMetadata, usesAtomicPermit,
  observeAtomicPermit, runAtomicPermit } from "./atomic-permit.mjs";

const rows=[
  {
    "path": "test/built-ins/Atomics/wait/bigint/cannot-suspend-throws.js",
    "section": "built-ins",
    "flags": [
      "CanBlockIsFalse"
    ],
    "features": [
      "Atomics",
      "BigInt",
      "SharedArrayBuffer",
      "TypedArray"
    ],
    "modes": [
      "sloppy",
      "strict"
    ],
    "harness": [
      "assert.js",
      "sta.js"
    ],
    "includes": [],
    "phase": "positive",
    "type": null,
    "sha256": "a50c3ea8b091595cec16dd1e08a5638377f89ee12059daaebecebd1b57fa45b7"
  },
  {
    "path": "test/built-ins/Atomics/wait/cannot-suspend-throws.js",
    "section": "built-ins",
    "flags": [
      "CanBlockIsFalse"
    ],
    "features": [
      "Atomics",
      "SharedArrayBuffer",
      "TypedArray"
    ],
    "modes": [
      "sloppy",
      "strict"
    ],
    "harness": [
      "assert.js",
      "sta.js"
    ],
    "includes": [],
    "phase": "positive",
    "type": null,
    "sha256": "d221d4db2404e7cd482c2e985a34e0a739c91cb9bd9ed5169fcc4fdfba5a1499"
  }
];
const profile="atomicPermit";

for (const row of rows) {
  assert.equal(atomicPermitFor(row.path),profile);
  assert.ok(usesAtomicPermit(row,profile));
  assert.ok(usesAtomicPermit(row,"atomicWaitGate"));
  assert.equal(atomicPermitMetadata(row,profile).big,row.path.includes("/bigint/"));
  for (const change of [
    {path:"test/other.js"},{section:"language"},{phase:"runtime"},{type:"TypeError"},
    {features:[]},{includes:["atomicsHelper.js"]},{flags:[]},{flags:["CanBlockIsTrue"]},
    {modes:["strict"]},{modes:["strict","sloppy"]},{sha256:"0".repeat(64)},
    {harness:["sta.js","assert.js"]},
  ]) assert.throws(()=>atomicPermitMetadata({...row,...change},profile));
  assert.throws(()=>atomicPermitMetadata(row,"atomicWaitGate"));
  const item={row,source:"0;",profile};
  const harness=new Map([["assert.js",""],["sta.js",""]]);
  assert.throws(()=>runAtomicPermit(item,harness,"module"),/Unregistered nonblocking mode/);
  for (const mode of row.modes) {
    assert.throws(()=>runAtomicPermit(item,harness,mode),/Unrecognized nonblocking source/);
  }
}

// The host runner itself must never lose permission.
function baseline() {
  const a=new Int32Array(new SharedArrayBuffer(4));
  assert.equal(Atomics.wait(a,0,0,0),"timed-out");
}
baseline();
assert.equal(observeAtomicPermit().verified,true);
baseline();
assert.equal(observeAtomicPermit().verified,true);
baseline();
