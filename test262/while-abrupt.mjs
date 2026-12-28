import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/do-while/S12.6.1_A2.js",{"sha256":"876525d3ee992f4bca9c11e74eacb96d59ae32442f2a96851c8ff694aa889287","kind":"absent","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A2.js",{"sha256":"39371df6c772e6416da7deb9108685e30cf3056d19db9333b44db70aec747ab3","kind":"throw","probes":2,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A9.js",{"sha256":"e9bba4874c557285b535437225b369c134480966ad8af9c79c0188630ca3e0f6","kind":"body","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A9.js",{"sha256":"dc400b1f95254ed25cc560e2db4429bb1be1151607d9e878e924505332c3afcb","kind":"body","probes":2,"order":"pre"}],
  ["test/language/statements/do-while/S12.6.1_A4_T1.js",{"sha256":"0909e56b55dacd736caa86c1668d23d1157da91b026c8e6b53911a4245b22318","kind":"break","probes":2,"order":"post"}],
  ["test/language/statements/while/S12.6.2_A4_T1.js",{"sha256":"5e6945c3035d331a79c36244c17c9b500852590d679277c4d169f5febb75902e","kind":"break","probes":2,"order":"pre"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorWhileAbrupt,
};

const left = "__in__do__before__break";
const right = "__in__do__after__break";
const names = ["__in__do","__in__while","x","abbracadabra","abaracadabara","e",left,right];

function plan(spec) {
  switch (spec.kind) {
    case "absent": return [["__in__do","reached",1,1]];
    case "throw": return [];
    case "body": return [["x",1,1,spec.order === "pre" ? 2 : 1]];
    case "break": return [[left,"reached",1,1],[right,undefined,0,1]];
    default: assert.fail(spec.kind);
  }
}

function trace(source,mode,path,spec,slots) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  const [Test262Error,reference] = new Script(`
    class Test262Error extends Error {}
    [Test262Error,ReferenceError.prototype]
  `).runInContext(ctx,{ timeout:1000 });
  let caught = 0;
  Object.defineProperty(Test262Error,Symbol.hasInstance,{
    value(error) {
      assert.equal(Object.getPrototypeOf(error),reference,path);
      caught++;
      return Function.prototype[Symbol.hasInstance].call(Test262Error,error);
    }
  });
  const checks = [];
  for (const [name,expected,writes,reads] of slots) {
    let value, puts = 0, gets = 0;
    Object.defineProperty(ctx,name,{
      enumerable:true,configurable:true,
      get() {
        assert.equal(puts,gets === 0 && reads === 2 ? 0 : writes,path);
        if ((name === "x" && puts === 1) || name === "__in__do") assert.equal(caught,1,path);
        gets++;
        return value;
      },
      set(next) {
        assert.equal(caught,0,path);
        assert.ok(puts < writes,path);
        assert.equal(next,expected,path);
        value = next;
        puts++;
      }
    });
    checks.push(() => {
      assert.equal(puts,writes,path);
      assert.equal(gets,reads,path);
      assert.equal(value,expected,path);
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(caught,spec.kind === "body" || spec.kind === "absent" ? 1 : 0,path);
  assert.equal("__in__while" in ctx,false,path);
  for (const check of checks) check();
}

function monitorWhileAbrupt(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  for (const name of names) assert.equal(name in ctx,false,path);
  const slots = plan(spec);
  const expected = new Map(slots);
  return result => {
    assert.equal(result,undefined,path);
    for (const name of names) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.equal(Boolean(d),expected.has(name),path);
      if (d) {
        assert.equal(d.writable,true,path);
        assert.equal(d.value,expected.get(name),path);
      }
    }
    trace(source,mode,path,spec,slots);
  };
}
