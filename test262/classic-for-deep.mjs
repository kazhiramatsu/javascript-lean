import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/S12.6.3_A10.1_T1.js",{"sha256":"e5f51949b1eedfe8139408e6353921f8dff092d5673894e27ca3d3c951fcf13d","profile":"classicForDeepSloppy","kind":"mixed","probes":17}],
  ["test/language/statements/for/S12.6.3_A10.1_T2.js",{"sha256":"6271b018de5281d7ce0feb7ef251569c5e4ae1221d8f2c8ba63325385a03dc90","profile":"classicForDeep","kind":"mixed","probes":17}],
  ["test/language/statements/for/S12.6.3_A10_T1.js",{"sha256":"27166f7e6e1cda3b077d9271c0a5a1a0e15db50bb5f12faa70a620262c02bd97","profile":"classicForDeepSloppy","kind":"assignment","probes":17}],
  ["test/language/statements/for/S12.6.3_A10_T2.js",{"sha256":"e55eab92c772ae3dd2a019de61da2a117e42793a8207bde50106ca67ed340448","profile":"classicForDeep","kind":"assignment","probes":17}],
]);

function observer(profile) {
  return {
    paths: [...cases].filter(([,spec]) => spec.profile === profile).map(([path]) => path),
    get: path => cases.get(path),
    monitor: monitorClassicForDeep,
  };
}

export const classicForDeep = observer("classicForDeep");
export const classicForDeepSloppy = observer("classicForDeepSloppy");

const slots = Array.from({length:9},(_,i) => "index"+i);
const declaredInHeads = new Set([0,1,4,5,7,8]);
const deepest = "__in__deepest__loop";

// A row with second entry zero has a zero last entry. Otherwise
// the last entry independently ranges over zero and one.
function table() {
  const rows = ["000000000","100000000"];
  for (let ones=2;ones<=8;ones++) {
    const start = "1".repeat(ones) + "0".repeat(8-ones);
    rows.push(start+"0",start+"1");
  }
  return rows;
}

function hoisted(spec,i) {
  return spec.profile === "classicForDeep" ||
    (spec.kind === "mixed" && declaredInHeads.has(i));
}

function cell(ctx,name,value,declared,path) {
  const d = Object.getOwnPropertyDescriptor(ctx,name);
  assert.ok(d,path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.configurable,!declared,path);
}

function trace(source,mode,path,spec,rows) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  let seen = 0, current;
  Object.defineProperty(ctx,"__str",{
    configurable:true,enumerable:true,
    get() { return current; },
    set(text) {
      assert.ok(seen < spec.probes,path);
      if (!seen) {
        cell(ctx,deepest,undefined,true,path);
        for (const [i,name] of slots.entries()) {
          assert.equal(Object.hasOwn(ctx,name),hoisted(spec,i),path);
          assert.equal(ctx[name],undefined,path);
        }
        assert.equal(text,"",path);
      } else {
        const row = rows[seen-1];
        assert.equal(text,current+row+"\n",path);
        for (const [i,name] of slots.entries()) assert.equal(ctx[name],Number(row[i]),path);
      }
      current = text;
      seen++;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,spec.probes,path);
  assert.equal(current,rows.join("\n")+"\n",path);
}

function monitorClassicForDeep(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  if (spec.profile === "classicForDeepSloppy") assert.equal(mode,"sloppy",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const rows = table();
  return result => {
    assert.equal(result,undefined,path);
    cell(ctx,deepest,undefined,true,path);
    cell(ctx,"__str",rows.join("\n")+"\n",spec.profile === "classicForDeep",path);
    for (const [i,name] of slots.entries()) cell(ctx,name,2,hoisted(spec,i),path);
    assert.equal(Object.hasOwn(ctx,"e"),false,path);
    trace(source,mode,path,spec,rows);
  };
}
