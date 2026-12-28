import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/eval-code/indirect/realm.js",{"sha256":"045e0e81bbc08bf23b6fe7e51b42187eb791280004d6b6c55dc926068d418c06","kind":"otherRealm","profile":"evalOtherRealm","dynamic":true}],
]);


const profiles = new Map([["evalOtherRealm",{flags:[],modes:["sloppy","strict"]}]]);
export const {permitsEval,verifyEval,requireSource} = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  assert.ok(permitsEval(row,spec.profile),path);
  const same = sameChecks(ctx,path,[["undefined","undefined"],[23,23]]);
  const clean = noFailure(ctx,path);
  const localEval = ctx.eval;
  const localType = ctx.TypeError;
  for (const name of ["other","otherEval","x","$262"]) assert.equal(name in ctx,false,path);
  const readGlobal = new Script("globalThis");
  let global, intrinsic;
  let count = 0;
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(args.length,0,path);
      assert.equal(++count,1,path);
      const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
      global = readGlobal.runInContext(fresh,{timeout:1000});
      intrinsic = global.eval;
      assert.notEqual(global,ctx,path);
      assert.notEqual(intrinsic,localEval,path);
      assert.notEqual(global.TypeError,localType,path);
      assert.equal("x" in global,false,path);
      return Object.freeze({__proto__:null,global});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,1,path);
    same();
    clean();
    assert.equal("x" in ctx,false,path);
    expectData(path,ctx,"other",global,true,true,false);
    expectData(path,ctx,"otherEval",intrinsic,true,true,false);
    expectData(path,ctx,"eval",localEval,true,false,true);
    expectData(path,global,"eval",intrinsic,true,false,true);
    expectData(path,global,"x",23,true,true,true);
  };
}
export const evalOtherRealm = makeObserver(cases,monitor);
