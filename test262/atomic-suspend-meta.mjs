import assert from "node:assert/strict";
import { helpers } from "./atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/wait/bigint/false-for-timeout-agent.js",{"sha256":"30818849f231757c0fce413f31fa235c63236f9268eab982ce58078d427fade1","kind":"offBig","profile":"atomicSuspend2023Worker","probes":4,"child":["71d147be8b53eb62234572b6c2ca63eaf78507361ea69155ceaa9c31aed755a4"]}],
  ["test/built-ins/Atomics/wait/bigint/false-for-timeout.js",{"sha256":"0bf627f3b7354bbb37d02abc8c3ca4774873fe3cf87472849920c3572a434b39","kind":"offBig","profile":"atomicSuspend2023","probes":3,"child":[]}],
  ["test/built-ins/Atomics/wait/bigint/negative-timeout-agent.js",{"sha256":"098159fb9b6c3619ee5eaf445333bf5b20088fc46e9227c8de383bfd3550b014","kind":"minusBig","profile":"atomicSuspend2023Worker","probes":2,"child":["714dbfefa5f1b62f330d12ed82f3f93c2aa2646c5cc6ad53a3ead558c3dcd44e"]}],
  ["test/built-ins/Atomics/wait/bigint/negative-timeout.js",{"sha256":"bf49f8eb232a16c35d2f4f1b1942e71658ded2de87eb086648c9a5bd089d3d6c","kind":"minusBig","profile":"atomicSuspend2023","probes":1,"child":[]}],
  ["test/built-ins/Atomics/wait/false-for-timeout-agent.js",{"sha256":"1f155c405b5b137c902e5e385a5a39a858444ad63941bdde5ca6762844e978a2","kind":"off","profile":"atomicSuspend2023Worker","probes":4,"child":["139b18c2f17ac1b66340b418ed706f9247a3c5ab4f29756863450704db89264a"]}],
  ["test/built-ins/Atomics/wait/false-for-timeout.js",{"sha256":"459f488c29885d2b5b9e8ae5d8506ac1b76654be41a1cb9109016160b007ab6e","kind":"off","profile":"atomicSuspend2023","probes":3,"child":[]}],
  ["test/built-ins/Atomics/wait/negative-timeout-agent.js",{"sha256":"8d2236937f9a3d792cfda706d7d7703642c21bbda26729ca29421d89cb3865eb","kind":"minus","profile":"atomicSuspend2023Worker","probes":2,"child":["2b5f63669032d48ace2fc97f40b63709cd9cc1ca3134756bbfa60f650d5bd978"]}],
  ["test/built-ins/Atomics/wait/negative-timeout.js",{"sha256":"8e54e4d26098da74a16f0a87ebe0166da7c5f139088600cbcfefe843b55a2bfb","kind":"minus","profile":"atomicSuspend2023","probes":1,"child":[]}],
  ["test/built-ins/Atomics/wait/null-for-timeout-agent.js",{"sha256":"407d2a0a8bf72382dfeb22b711cce26ea562a8b2da1c79e941c50315e78f7a30","kind":"nil","profile":"atomicSuspend2023Worker","probes":4,"child":["84ab45f9083b518f47d9548cd290251f90f7aab455a92e7a3b99860a9d4615e0"]}],
  ["test/built-ins/Atomics/wait/null-for-timeout.js",{"sha256":"74cd4a05501ced70d81d297bdb726732e554738a45f60c3ae079173c3bd1375b","kind":"nil","profile":"atomicSuspend2023","probes":3,"child":[]}],
  ["test/built-ins/Atomics/wait/object-for-timeout-agent.js",{"sha256":"c7ecd98803298b5fbc82f6f68d16bce6f3246800a9ef79b526ae55be06d41d0f","kind":"obj","profile":"atomicSuspend2023Worker","probes":4,"child":["0e3d11adb805f0f615104d1ef9f42dfa1f865ed7d5c8e7fa02f5d570fc990aae"]}],
  ["test/built-ins/Atomics/wait/object-for-timeout.js",{"sha256":"3e7fccb90cd4932270f729322bde5da5efce8e91165827fe7853c5c6b80f4329","kind":"obj","profile":"atomicSuspend2023","probes":3,"child":[]}],
  ["test/built-ins/Atomics/wait/true-for-timeout-agent.js",{"sha256":"742792a79f511dd8581771d134c8355bd39d7eb90b70884e6ef5e3a810680cec","kind":"on","profile":"atomicSuspend2023Worker","probes":4,"child":["a07227239a5290ecf3beb1c50b1e9c0cb927bc1f0262bf12ca71fb14d0354de5"]}],
  ["test/built-ins/Atomics/wait/true-for-timeout.js",{"sha256":"f3f60f9182f295f3dbb3faf4e77c1af6862b3910c444b42c6bfa7746fccbc3f8","kind":"on","profile":"atomicSuspend2023","probes":3,"child":[]}],
]);

export function atomicSuspendProfile(profile) {
  return profile==="atomicSuspend2023" || profile==="atomicSuspend2023Worker";
}

export function planFor(spec) {
  const big=spec.kind.endsWith("Big");
  const kind=big?spec.kind.slice(0,-3):spec.kind;
  const worker=spec.profile==="atomicSuspend2023Worker";
  const counts=kind==="minus"?1:3;
  const expect={off:false,on:true,nil:null,obj:0,minus:worker?-5:-1};
  assert.ok(Object.hasOwn(expect,kind));
  return {worker,big,kind,counts,name:big?"i64a":"i32a",bytes:big?32:16,
    value:expect[kind],zero:big?0n:0,one:big?1n:1};
}

export function validateAtomicSuspend(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec && spec.profile===profile && atomicSuspendProfile(profile),row.path);
  const {big,kind,worker,counts}=planFor(spec);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.equal(spec.probes,counts+Number(worker),row.path);
  assert.equal(spec.child.length,Number(worker),row.path);
  const features=["Atomics",...(big?["BigInt"]:[]),"SharedArrayBuffer",
    ...(!worker && kind!=="minus"?["Symbol","Symbol.toPrimitive"]:[]),"TypedArray"];
  const includes=worker?["atomicsHelper.js"]:[];
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,features,worker?[]:["CanBlockIsTrue"],["sloppy","strict"],includes,
      ["assert.js","sta.js",...includes]],row.path);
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
  const spec=validateAtomicSuspend(row,profile);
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
