import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/S12.6.3_A13.js",{"sha256":"943aebefa9ff66d787a3afffd684eafb98d393f66d893054ba60e3fefae1ada9","kind":"hoist","writes":8,"probes":0}],
  ["test/language/statements/for/S12.6.3_A14.js",{"sha256":"20af24357eea8455e30ecd0399d8236d0cbe50bee374049411d6b305ee0389e1","kind":"sequence","writes":57,"probes":0}],
  ["test/language/statements/for/S12.6.3_A15.js",{"sha256":"1b9fef64e0a07d6a2bb83f97beb8947029cb32e3d5188cc38531973ceb3095d0","kind":"break","writes":11,"probes":0}],
  ["test/language/statements/for/head-init-async-of.js",{"sha256":"545f20abf54ef38894255ca030c8db5eb06d69a783781eba27a420f0d0d63b44","kind":"arrow","writes":22,"probes":1}],
  ["test/language/statements/for/head-var-bound-names-in-stmt.js",{"sha256":"49b7c7b3547ccacf77a6d9963bea8f8c9fc901959353101f4f0a6ea5aeb17eba","kind":"var","writes":4,"probes":1}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForUpdate,
};

const all = ["i","j","index","counter","x","iterCount","first"];
const series = (name,values) => values.map(value => [name,value]);
const range = n => Array.from({length:n+1},(_,i) => i);

function pattern(kind) {
  switch (kind) {
    case "hoist": return series("index",[undefined,...range(6)]);
    case "sequence": {
      const pairs = (xs) => xs.flatMap((value,j) => [["j",j],["i",value]]);
      return [...series("i",range(10)),...pairs([1,2,4,8,16]),...pairs([16,8,4,2,1]),
        ...pairs([10,9,8,7,6,5,4,3,2,1]),...pairs([2,4,16])];
    }
    case "break": return series("i",[0,0,0,0,1,2,3,6,7,14,15]);
    case "arrow": return [["i",0],["counter",0],
      ...range(10).slice(1).flatMap(i => [["counter",i],["i",i]])];
    case "var": return [["iterCount",0],["first",true],["iterCount",1],["first",false]];
    default: throw new Error("unknown counter profile");
  }
}

function assertions(ctx,path,spec) {
  let probes = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(probes < spec.probes,path);
      const expect = spec.kind === "arrow" ? 10 : 1;
      assert.equal(args.length,2,path);
      assert.equal(args[0],expect,path);
      assert.equal(args[1],expect,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      probes++;
      return result;
    }
  });
  return () => assert.equal(probes,spec.probes,path);
}

function trace(source,mode,path,events,names) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script(`
    class Test262Error extends Error {}
    const assert = { sameValue(a,b) { if (!Object.is(a,b)) throw new Test262Error(); } };
  `).runInContext(ctx,{ timeout:1000 });
  let seen = 0;
  for (const name of names) {
    let value;
    Object.defineProperty(ctx,name,{
      enumerable:true,configurable:true,
      get() { return value; },
      set(next) {
        assert.ok(seen < events.length,path);
        assert.equal(events[seen][0],name,path);
        assert.equal(events[seen][1],next,path);
        value = next;
        seen++;
      }
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,events.length,path);
}

function monitorClassicForUpdate(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const events = pattern(spec.kind);
  assert.equal(events.length,spec.writes,path);
  const bindings = new Map(events);
  if (spec.kind === "var") bindings.set("x",undefined);
  const final = assertions(ctx,path,spec);
  return result => {
    assert.equal(result,undefined,path);
    final();
    for (const name of all) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.equal(Boolean(d),bindings.has(name),path);
      if (d) {
        assert.equal(d.writable,true,path);
        assert.equal(d.value,bindings.get(name),path);
      }
    }
    trace(source,mode,path,events,bindings.keys());
  };
}
