import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-no-operation.js",{"sha256":"7f7678343a5ce25d9b41ed5470dc22070f092f1f2fe21870454d0c078b59a627","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"none64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-add.js",{"sha256":"8591c5b129e99b0a4517647a6d4f68dccca147fb287e37ef83f2b390319877b9","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"add64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-and.js",{"sha256":"9cedcae623533fa85d49bb8cbb1d3eea3891f69549c22b14da181f01563a21c0","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"and64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-compareExchange.js",{"sha256":"6b4f909e3534faa5fbc99efbdc3b0f2d7ed88cee724f96b30af6bced011d8095","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"compareExchange64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-exchange.js",{"sha256":"3cee2d0e333d52d2142cd86d00d9897490f458d99f6eb1b7c5e04371d236dc07","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"exchange64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-or.js",{"sha256":"d08f6aed21b975147d326ad9f616d4a6bb0d945927532e63761dd55a62039dc4","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"or64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-store.js",{"sha256":"cb185d75242c053685d6ee4758207b5157fb1f328fe15bbbfcfa31f3bd5f1cbe","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"store64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-sub.js",{"sha256":"4b5b9868e6a4774b2fb69bd8c236e7c6aec99061a77b2672ac23ef5b201118ec","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"sub64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/bigint/no-spurious-wakeup-on-xor.js",{"sha256":"de90e540c143c5cb50023076a01e6316a972e9f236576370d292ec64a25c4dd7","child":"12555e7374a5c1938bc7f4fe7f4aa5f706c36837bf772e6d25590dac65f88597","kind":"xor64","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-no-operation.js",{"sha256":"9d806b453d15f27188b271f2214e26c0752534b427784d32313fada1720d678f","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"none32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-add.js",{"sha256":"7795d53ff56eb8a9b4ca14f74bca9469b99369a8b22f45d8cd9a593a221b0f3e","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"add32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-and.js",{"sha256":"c58e769cd2472d706c92ac4df2771998b83688b8f7dabae6b29a7ee6f8b9a9f9","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"and32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-compareExchange.js",{"sha256":"fb28eca939b0833c7d8cfe5f707673de5f3bdf20b9a6456349d42e95852abecd","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"compareExchange32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-exchange.js",{"sha256":"7bf270e195246064bef06d6f4d8f5b4263d68e934a247a3b776f25fd0377fc77","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"exchange32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-or.js",{"sha256":"1be5e5cca2aee87ee89f3b2a90ad3b6b027d879e8e7c011c524f7be22cad64cf","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"or32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-store.js",{"sha256":"b6babe1aa7b06920dc821f400437f632e8d3d55df20e56a1f2a61485ee055a1f","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"store32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-sub.js",{"sha256":"26c9f572e814c38067f0b095f016ef9c73b9e11a1e6db544438e83f5478cce10","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"sub32","profile":"asyncAtomicWake","probes":5}],
  ["test/built-ins/Atomics/waitAsync/no-spurious-wakeup-on-xor.js",{"sha256":"cbaf61b300200aafcedd1d0b33c3649e259dde885a17a7df37e6eb1839fe10ff","child":"6cf40ee52fec952bdd1642ff529edb54f212e0173745b659ac9516078639d4f0","kind":"xor32","profile":"asyncAtomicWake","probes":5}],
]);

export const asyncAtomicWakeFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicWake(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual(row.features,["Atomics.waitAsync","SharedArrayBuffer","TypedArray","Atomics",
    ...(path.includes("/bigint/") ? ["BigInt"] : []),"arrow-function","async-functions"],path);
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
  const spec=validateAsyncAtomicWake(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}

export {helpers};

export function planFor(kind) {
  const m=/^(none|and|add|store|sub|compareExchange|exchange|xor|or)(32|64)$/.exec(kind);
  assert.ok(m,kind);
  const [,op,width]=m, big=width==="64";
  const zero=big?0n:0, one=big?1n:1, ten=big?10n:10;
  const value=op==="store"?ten:op==="sub"?-one:["and","none"].includes(op)?zero:one;
  const args=op==="compareExchange"?[0,zero,one]:[0,op==="store"?ten:one];
  return {op,big,bytes:big?32:16,zero,one,value,args,reply:op==="store"?ten:zero};
}
