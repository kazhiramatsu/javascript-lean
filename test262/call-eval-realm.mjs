import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/call/eval-realm-indirect.js",{"sha256":"6d68d9c5a8b02855d5826939693196344f8a1c16c5aafd07b230f8329d5466c6","profile":"evalForeignSloppy","kind":"indirect","probes":1,"dynamic":true}],
]);


const profiles = new Map([["evalForeignSloppy",{flags:["noStrict"],modes:["sloppy"]}]]);
export const {permitsEval,verifyEval,requireSource} = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  assert.ok(permitsEval(row,spec.profile),path);
  const same = sameChecks(ctx,path,[["outside","outside"]]);
  const clean = noFailure(ctx,path);
  const localEval = ctx.eval;
  const localType = ctx.TypeError;
  for (const name of ["result","x","$262"]) assert.equal(name in ctx,false,path);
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
    assert.equal("result" in global,false,path);
    expectData(path,ctx,"x","outside",true,true,false);
    expectData(path,ctx,"result","outside",true,true,false);
    expectData(path,ctx,"eval",localEval,true,false,true);
    expectData(path,global,"eval",intrinsic,true,false,true);
    expectData(path,global,"x","inside",true,true,true);
  };
}
export const evalForeignSloppy = makeObserver(cases,monitor);
