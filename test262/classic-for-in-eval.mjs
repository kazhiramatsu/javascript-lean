import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/S12.6.3_A5.js",{"sha256":"faa76aeb8f0c2a10f7d95f52527fc5be18e18e306d8dd9f2905019c8828ca146","probes":3}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForInEval,
};

export function permitsEval(row) {
  return cases.has(row.path) && cases.get(row.path).sha256 === row.sha256;
}

function descriptor(ctx,name,path) {
  const d = Object.getOwnPropertyDescriptor(ctx,name);
  assert.ok(d,path);
  assert.equal(d.configurable,false,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.writable,true,path);
  return d.value;
}

function elements(arr,path) {
  assert.ok(Array.isArray(arr),path);
  assert.equal(arr.length,5,path);
  for (let i=0; i<5; i++) {
    assert.ok(Object.hasOwn(arr,i),path);
    assert.equal(arr[i],i+1,path);
  }
}

function effects(row,mode,spec,source) {
  const { path } = row;
  const ctx = scriptContext({ codeGeneration:{ strings:permitsEval(row),wasm:false } });
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  let arr, i, collections = 0, writes = 0, reads = 0;
  const sloppy = mode === "sloppy";
  Object.defineProperty(ctx,"arr",{
    enumerable:true,configurable:true,
    get() {
      assert.ok(collections < spec.probes,path);
      assert.equal(reads,1,path);
      assert.equal(i,sloppy && collections === 2 ? true : 1,path);
      collections++;
      return arr;
    },
    set(value) {
      assert.equal(arr,undefined,path);
      elements(value,path);
      arr = value;
    }
  });
  Object.defineProperty(ctx,"i",{
    enumerable:true,configurable:true,
    get() {
      assert.equal(collections,0,path);
      reads++;
      return i;
    },
    set(value) {
      assert.ok(writes === 0 || (sloppy && writes === 1),path);
      assert.equal(value,writes === 0 ? 1 : true,path);
      assert.equal(collections,writes === 0 ? 0 : 2,path);
      i = value;
      writes++;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(writes,sloppy ? 2 : 1,path);
  assert.equal(reads,1,path);
  assert.equal(collections,spec.probes,path);
  elements(arr,path);
}

function monitorClassicForInEval(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(permitsEval(row),path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  assert.ok(!("i" in ctx) && !("arr" in ctx),path);
  let failures = 0;
  ctx.Test262Error = new Proxy(ctx.Test262Error,{
    construct(fn,args,target) {
      failures++;
      return Reflect.construct(fn,args,target);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(failures,0,path);
    elements(descriptor(ctx,"arr",path),path);
    assert.equal(descriptor(ctx,"i",path),mode === "strict" ? 1 : true,path);
    effects(row,mode,spec,source);
  };
}
