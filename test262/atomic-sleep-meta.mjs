import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { helpers } from "./atomic-agent-meta.mjs";

const cases=new Map([
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-no-operation.js",{"sha256":"9002df4475d2b76914f49e2c431e77a3396a1cc114f0715078fbdf8eb11346ee","kind":"noneBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-add.js",{"sha256":"1a661c6660fbb3a33fbc097ff1af549ec5995e69758871b4851f88d36531a676","kind":"addBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-and.js",{"sha256":"8e097032ed544fcbf3c0290d4324dfbb3fa782c8669b3299b74b580b4af9223c","kind":"andBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-compareExchange.js",{"sha256":"0900f28d7cedcd006904fea08be5953415c83af9ea579ac1c31b12efb7ae612a","kind":"compareExchangeBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-exchange.js",{"sha256":"27e9693ceb73db3d177d57899cf5240251af31617cb31d7ca8c21aa3848130f3","kind":"exchangeBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-or.js",{"sha256":"b31f24fa0de4383b7a85d504629a181cba7d8400707664fc084c90c7ca29d57c","kind":"orBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-store.js",{"sha256":"ace9fe8ca799b7c9898a263f10df37beaf2ca97cc1aaaed5382aaeedce275989","kind":"storeBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-sub.js",{"sha256":"5a1a1b1eff5407f32f2195f4f5a45f610c51dfae67d7e4fcf5230d600957c546","kind":"subBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/bigint/no-spurious-wakeup-on-xor.js",{"sha256":"c4c1bf8012da172bdc5114e995869a5a82a2b01d88fd6a53a39d7fffc5445e3e","kind":"xorBig","profile":"atomicSleep2023","probes":3,"child":["5b2e2ede0295c5510d87ad84acf0959c2437f7e4ccc58d25d2e9257767cf69e8"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-no-operation.js",{"sha256":"7436557067aa3940e9882a53387257a60ef034d6173c10335ad8f5415d15ceb9","kind":"none","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-add.js",{"sha256":"672834f107ba1c574a19323aca5284b45dbf6db0384892e9388629127ca7015c","kind":"add","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-and.js",{"sha256":"f4b63fb173a054c591a38d36bdf2d74181c1596571b3f2857d501b4c3cda1469","kind":"and","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-compareExchange.js",{"sha256":"51129ba0e54af3cea300b23b85a631f2186dab1e264b7b05edb214e1d4048eb4","kind":"compareExchange","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-exchange.js",{"sha256":"03068ee53c5a70deb59271de3311190e9524c0dffa1a081a17593103a1e1c9c9","kind":"exchange","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-or.js",{"sha256":"6e15a69b550977979fe2bed9a60d667a0e194f2a7ade50bc92f1e82c2fe3a086","kind":"or","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-store.js",{"sha256":"f018200f54d42e169cda405f92f99f017abae44bb2aae18319633d857d3d7171","kind":"store","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-sub.js",{"sha256":"3f77bf071ef009ebb098d3a43e2670b847bea3954177df1751252dcd07f1c5e5","kind":"sub","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}],
  ["test/built-ins/Atomics/wait/no-spurious-wakeup-on-xor.js",{"sha256":"be9af683186fd217591b733ca6cb685db3b091b28331cdfd609d0cb756fb9e04","kind":"xor","profile":"atomicSleep2023","probes":3,"child":["7661f969cd7512864d802c54e922b2c2fd793ac7817cffbbea5bd8041ea0f54b"]}]
]);

export function planFor(spec) {
  const operation=/^(add|and|compareExchange|exchange|none|or|store|sub|xor)(Big)?$/.exec(spec.kind);
  assert.ok(operation);
  const op=operation[1], big=!!operation[2];
  const zero=big?0n:0, one=big?1n:1, operand=big?0x111111n:0x111111;
  const value=op==="store"?operand:op==="sub"?-one:["none","and"].includes(op)?zero:one;
  const args=op==="compareExchange"?[0,zero,one]:[0,op==="store"?operand:one];
  return {big,op,value,one,zero,args,reply:op==="store"?operand:zero,
    bytes:big?32:16,name:big?"i64a":"i32a"};
}

export function validateAtomicSleep2023(row,profile) {
  const {path}=row,spec=cases.get(path);
  assert.ok(spec && profile===spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  const {big}=planFor(spec);
  assert.equal(path.includes("/bigint/"),big,path);
  assert.equal(spec.child.length,1,path);
  assert.equal(spec.probes,3,path);
  const features=["Atomics",...(big?["BigInt"]:[]),"SharedArrayBuffer","TypedArray"];
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,features,[],["sloppy","strict"],["atomicsHelper.js"],
     ["assert.js","sta.js","atomicsHelper.js"]],path);
  return spec;
}

export function identifyChild(path,id,code) {
  const spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(id,0,path);
  assert.equal(typeof code,"string",path);
  assert.equal(sha256(code),spec.child[0],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAtomicSleep2023(row,profile);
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
