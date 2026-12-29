import assert from "node:assert/strict";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/poisoned-object-for-timeout-throws-agent.js",{"sha256":"6ad68fb13133e6a3d9c9c3a4147aae67ea28e0bdd35abe8e854b200306c0388c","profile":"asyncAtomicAgent","kind":"poison64","probes":5,"child":"82dcf85074509cdd75d430d40c0dd5002fe9b79a7d0ea1ecf54a7b936977f17c"}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-index-throws-agent.js",{"sha256":"8891e71be5469ab37604c7f0c9e937313b93763d875198ad1be1404b5350ed37","profile":"asyncAtomicAgent","kind":"index64","probes":5,"child":"4191435608c93bf56ca5751620c56cfedab4f18f770e175beb25b278a0cefe40"}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-timeout-throws-agent.js",{"sha256":"483bb8c645df2894f65c213f692ffdbda72133c64c88587bf683b236d612d52f","profile":"asyncAtomicAgent","kind":"deadline64","probes":5,"child":"57316a3939fffdc301ac8db05894e3bf83c797ef7eb9dc11602ab9c506fa8dec"}],
  ["test/built-ins/Atomics/waitAsync/bigint/symbol-for-value-throws-agent.js",{"sha256":"f1cb28d1e04728c1310aabccd0e2745bc1bfb1fb81918208006afdeae1ff7973","profile":"asyncAtomicAgent","kind":"expected64","probes":5,"child":"7a7c8c939f31ac8acabd3bec172536928e94b216ca19fd0880ac3cf322682274"}],
  ["test/built-ins/Atomics/waitAsync/bigint/value-not-equal-agent.js",{"sha256":"4e13de56d603f313b78cc7b27ebd8cefbd89ef29c25c8723c31a93443c7e4fa1","profile":"asyncAtomicAgent","kind":"store64","probes":5,"child":"ae442d1e85e250fdf262e709b47e50af0f354809758dcd788d88a19c548298d8"}],
  ["test/built-ins/Atomics/waitAsync/poisoned-object-for-timeout-throws-agent.js",{"sha256":"a263dfdac258c67dba819efeb01c42e861b8ed6c2b50b5664e20fd5116dc2fe1","profile":"asyncAtomicAgent","kind":"poison32","probes":5,"child":"c6dea0d6722cad1bddc10e679a29c4c59bfb429233c8732c17d90ef091981fac"}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-index-throws-agent.js",{"sha256":"b65527d856d078a04926ba915a83b9207c38c5e30d7ae866391f10e5172f229a","profile":"asyncAtomicAgent","kind":"index32","probes":5,"child":"e1621906e389a8db7a2702e6034f54c748d9f051664d894044584d1b274c6f45"}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-timeout-throws-agent.js",{"sha256":"835da425dc2d51cfd852a931071a901aa90316422ec2402b49d76146b92aeed0","profile":"asyncAtomicAgent","kind":"deadline32","probes":5,"child":"75c23d34a7f36cb3dbd39b2e3aa44d686676ee71ced26ec05dd45dbc9456b8ec"}],
  ["test/built-ins/Atomics/waitAsync/symbol-for-value-throws-agent.js",{"sha256":"8beb9b3a6f404d1b85b7fd8fba7b9e549459d7de2650ecd0bbe742bdc221674e","profile":"asyncAtomicAgent","kind":"expected32","probes":5,"child":"01557f5a1d9bc0af14693f488339ad93b6d78102e068188d4db0aaef83bd5a15"}],
  ["test/built-ins/Atomics/waitAsync/value-not-equal-agent.js",{"sha256":"049e0bed8153d621b1757e5c95d45a9ab61ba1df141eb4f7bf829c81040ef7b4","profile":"asyncAtomicAgent","kind":"store32","probes":5,"child":"c40df0397c29d7a02589f4a825173587ebc57c594dbdcc7478f52d6c7e25a83c"}],
]);

export const helpers=new Map([...scripts,
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
  ["atomicsHelper.js","9486ad9ca3bef4672180553a5ba66e2d44d33139905c48629c080ff590db6cca"]]);

export const asyncAtomicAgentFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicAgent(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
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
  const spec=validateAsyncAtomicAgent(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export function planFor(id) {
  const big=id.endsWith("64"), kind=id.slice(0,-2), stored=kind==="store";
  assert.ok(["store","index","expected","deadline","poison"].includes(kind),id);
  assert.ok(big || id.endsWith("32"),id);
  const reports=stored ? ["42","not-equal"] :
    kind==="poison" ? ["poisonedValueOf","poisonedToPrimitive"] :
    ["A TypeError","B TypeError"];
  return {kind,big,empty:false,stored,reports,bytes:big ? 32 : 16, async:true,
    one:big ? 1n : 1, zero:big ? 0n : 0, saved:big ? 42n : 42};
}
