import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { bindings, counters, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/break/S12.8_A7.js",{"sha256":"af80f24ff90a804646692fc94abcac6e0d2617221c50436a8e63d85bc4a4e6dc","text":"break LABEL1"}],
  ["test/language/statements/continue/S12.7_A7.js",{"sha256":"4cc9ad8804129d5579ca16e0a1e83c3f15e6847d8d153e9cd71f0f28ddfef6bc","text":"continue LABEL1"}],
]);

export function permitsEval(row) {
  return cases.has(row.path) && cases.get(row.path).sha256 === row.sha256 &&
    row.modes.length === 2 && row.modes.includes("sloppy") && row.modes.includes("strict");
}

function transferTrace(row,mode,spec,source) {
  const {path} = row;
  assert.ok(permitsEval(row),path);
  assert.equal(spec,cases.get(path),path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  new Script("globalThis.Test262Error = class Test262Error extends Error {};")
    .runInContext(ctx,{timeout:1000});
  const clean = noFailure(ctx,path);
  const end = counters(ctx,path,["x","y"],[
    ["set","x",0],["set","y",0],["get","x",0],["set","x",1]
  ]);
  const target = ctx.SyntaxError;
  const intrinsic = ctx.eval;
  const hasInstance = ctx.Function.prototype[Symbol.hasInstance];
  let reads = 0, instances = 0;
  // The reference value must remain the realm's original eval, so
  // a wrapper function or Proxy here would invalidate the observation.
  Object.defineProperty(ctx,"eval",{get(){
    ++reads;
    return intrinsic;
  }});
  Object.defineProperty(target,Symbol.hasInstance,{
    value(v) {
      assert.equal(this,target,path);
      assert.equal(reads,1,path);
      assert.equal(Object.getPrototypeOf(v),target.prototype,path);
      assert.equal(v.constructor,target,path);
      assert.equal(Reflect.apply(hasInstance,this,[v]),true,path);
      ++instances;
      return true;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  assert.equal(new Script(code,{filename:path}).runInContext(ctx,{timeout:1000}),undefined,path);
  clean();end();
  assert.equal(reads,1,path);
  assert.equal(instances,1,path);
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  assert.ok(permitsEval(row),path);
  const clean = noFailure(ctx,path);
  return output => {
    assert.equal(output,undefined,path);
    clean();
    bindings(ctx,path,["x","y","LABEL1","e"],new Map([["x",1],["y",0]]));
    transferTrace(row,mode,spec,source);
  };
});
