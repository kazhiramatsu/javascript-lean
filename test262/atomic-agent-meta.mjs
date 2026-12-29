import assert from "node:assert/strict";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/notify-with-no-agents-waiting.js",{"sha256":"c4f49f9a52daab30e695cea6d8fe400a7ebd38dc41daef6843b763d1006ba718","profile":"atomicAgent","kind":"empty","probes":1,"child":"fad201482103a37ead50b0d0b319252f48a2da16c5a5a97023469c71b26b553f"}],
  ["test/built-ins/Atomics/wait/bigint/value-not-equal.js",{"sha256":"6ac2ae7a18c6081df18371c6dab12bb82430f37e92ec6a6c3ff9ff5ce59df700","profile":"atomicAgent","kind":"store64","probes":2,"child":"510a4e6ff1380ad62ba4b461701ca89332100f477f9798aed0ac5a5efeb489a8"}],
  ["test/built-ins/Atomics/wait/poisoned-object-for-timeout-throws-agent.js",{"sha256":"2780f367fba1a8090ac059185fc8dd3d7f92da10dea9261ff9eb00845ef3c266","profile":"atomicAgent","kind":"poison","probes":3,"child":"2ff7db25d2dc6e4dc672a2c51aec4e6563f3e4bdc10225d30da600aa8f3736c2"}],
  ["test/built-ins/Atomics/wait/symbol-for-index-throws-agent.js",{"sha256":"b255a1f336e1fa3de54eff1a885a5b8c52d1d307ca2d21e73e5a8c5cbb472c1f","profile":"atomicAgent","kind":"index","probes":3,"child":"31937a17a80b17285124b4d9d9bf3993f9cdda73dc9a75c3900acffbe03ec690"}],
  ["test/built-ins/Atomics/wait/symbol-for-timeout-throws-agent.js",{"sha256":"6d37e6f2f0db2518c31b41e08aa2479e07d425ed1510a5170a30277b8698c172","profile":"atomicAgent","kind":"deadline","probes":3,"child":"b06a49bcc818d4be067b8baefe79c0b0f4cd678745726d52d8f2e39fbf26b888"}],
  ["test/built-ins/Atomics/wait/symbol-for-value-throws-agent.js",{"sha256":"7176e285cd33104da37b6cc70a2f5e83a9165da02092ad15062088ed7d83b5de","profile":"atomicAgent","kind":"expected","probes":3,"child":"71c7b67475e9d9aab15117d6a33cc5cb020b270f091c0fc4b2ab608083f91cb0"}],
  ["test/built-ins/Atomics/wait/value-not-equal.js",{"sha256":"24a38831488f8794736387ab7cafc0528fc9fd9f2276b49a5e04d77f5ef0e4a7","profile":"atomicAgent","kind":"store32","probes":2,"child":"4f0974af9a9b32d51cf50e3113132696f266985ad5663eb1c90a7b6a4624212f"}],
  ["test/built-ins/Atomics/wait/wait-index-value-not-equal.js",{"sha256":"0c2103b7079f54cfbe0c57ccbaef6644bab370409dad2f32e6b0c3e9577dfa08","profile":"atomicAgent","kind":"fraction","probes":3,"child":"029dcf59e0b15b084a213ba6fc117c2a19e044f43c7ff8910c1fbb7b8a09f96f"}],
]);

export const helpers=new Map([...scripts,
  ["atomicsHelper.js","9486ad9ca3bef4672180553a5ba66e2d44d33139905c48629c080ff590db6cca"]]);

export const atomicAgentFor = path => cases.get(path)?.profile;

export function validateAtomicAgent(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
  return spec;
}

export function identifyChild(path,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child,path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicAgent(row,profile);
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
  const big=kind.endsWith("64"), empty=kind==="empty", stored=kind.startsWith("store");
  const reports=empty ? [] : stored ? ["42","not-equal"] :
    kind==="fraction" ? ["not-equal","not-equal"] :
    kind==="poison" ? ["poisonedValueOf","poisonedToPrimitive"] :
    ['Symbol("1")','Symbol("2")'];
  return {kind,big,empty,stored,reports,bytes:big ? 32 : empty ? 8 : 16,
    one:big ? 1n : 1, zero:big ? 0n : 0, saved:big ? 42n : 42};
}
