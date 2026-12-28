import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/do-while/S12.6.1_A1.js",{"sha256":"5b28dcb2a436a2611971f6c77b2963e7e2acc79db69a136575cb9644a686c9e6","kind":"primitive","probes":3,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A1.js",{"sha256":"5632a2fb1b7a1fa6c0add6eb5ed6ed9b8633a626684efa2273f96ae561caa0ad","kind":"primitive","probes":5,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A10.js",{"sha256":"6a855df7db139eae46a386cc21260bd57f0546d234c8ffb063d0fdae7f388e0c","kind":"typeof","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A10.js",{"sha256":"4a1959e0eada4b9034eb99f005dbcf0634676d64f3eb3e499c037d2531118dab","kind":"typeof","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A11.js",{"sha256":"12b8a6af6850ee77228dcf45d2f0151a368b3b8aef0a552a63cc35fc61edcb2e","kind":"object","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A11.js",{"sha256":"f8ec314f52934e54242be77fed4ddc26de3b19331ffea06a7ed5e1ca4fdb70f3","kind":"object","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A14_T1.js",{"sha256":"02303f10a0010ed92c02338479fc4984a85bbdb5c5251023917a60957ae4ea18","kind":"function","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A14_T1.js",{"sha256":"c32c46f33cb8a23410bea2436129e3542b1d4430d57e02c73898a607e3cd95be","kind":"function","probes":1,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A14_T2.js",{"sha256":"42e91e98451d629281890a6e636972096e67dc98c308303ac8e651a7f830d6ce","kind":"invoke","probes":1,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A14_T2.js",{"sha256":"0267d659893789f07be5e42fc6f34e06c661967c855f13c03b7b0a83ae5c66e7","kind":"invoke","probes":1,"order":"pre"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorWhileGuard,
};

const globals = ["__in__do", "check", "__reached", "f", "__func"];

function observations(spec) {
  const name = spec.kind === "typeof" ? "check"
    : ["function", "invoke"].includes(spec.kind) ? "__reached" : "__in__do";
  const writes = spec.kind === "primitive" ? (spec.order === "pre" ? [] : [1,2,3])
    : spec.kind === "typeof" ? [0,1] : [1];
  const reads = spec.probes + (spec.kind === "object" ? 1 : 0);
  return { name, writes, reads };
}

function trace(source,mode,path,spec) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  const { name, writes, reads } = observations(spec);
  let seen = 0, count = 0, current;
  Object.defineProperty(ctx,name,{
    enumerable:true,configurable:true,
    get() {
      assert.equal(seen,spec.kind === "primitive" ? (spec.order === "post" ? count + 1 : 0) : writes.length,path);
      count++;
      return current;
    },
    set(next) {
      assert.ok(seen < writes.length,path);
      assert.equal(next,writes[seen++],path);
      current = next;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,writes.length,path);
  assert.equal(count,reads,path);
}

function monitorWhileGuard(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const { name, writes } = observations(spec);
  for (const key of globals) assert.equal(key in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    for (const key of globals) {
      const d = Object.getOwnPropertyDescriptor(ctx,key);
      assert.equal(Boolean(d),key === name,path);
      if (d) {
        assert.equal(d.writable,true,path);
        assert.equal(d.value,writes.at(-1),path);
      }
    }
    trace(source,mode,path,spec);
  };
}
