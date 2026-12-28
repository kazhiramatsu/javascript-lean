import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { frozenTemplate, identity } from "./template-object.mjs";

const cases = new Map([
  ["test/language/expressions/tagged-template/cache-realm.js",{"sha256":"58da6b6a79dd1362b4973ee8306120c2c6aa84a0214e32b112892e4c555154ad","kind":"foreign","probes":1,"profile":"templateCacheRealm","dynamic":true}],
]);


const profile = "templateCacheRealm";
const gate = pinned(cases,new Map([[profile,{flags:[],modes:["sloppy","strict"]}]]));

// Authenticate the auxiliary realm. Returning false keeps the primary
// Script's string compilation gate closed, including for this profile.
export function verifyEval(row,kind,harness) {
  if (kind === profile) assert.equal(gate.verifyEval(row,kind,harness),true,row.path);
  return false;
}

function monitor(ctx,row,mode,spec,source) {
  const { path } = row;
  gate.requireSource(row,spec,source);
  assert.ok(gate.permitsEval(row,profile),path);
  const clean = noFailure(ctx,path);
  const localEval = ctx.eval;
  const localProto = ctx.Array.prototype;
  const names = ["other","strings1","strings2","$262"];
  for (const name of names) assert.equal(name in ctx,false,path);
  let count = 0;
  let seen = 0;
  let global, intrinsic, foreignProto;
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      assert.equal(args.length,0,path);
      assert.equal(++count,1,path);
      const fresh = scriptContext({codeGeneration:{strings:true,wasm:false}});
      global = new Script("globalThis").runInContext(fresh,{timeout:1000});
      intrinsic = global.eval;
      foreignProto = global.Array.prototype;
      assert.notEqual(global,ctx,path);
      assert.notEqual(intrinsic,localEval,path);
      assert.notEqual(foreignProto,localProto,path);
      return Object.freeze({__proto__:null,global});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(target,receiver,args) {
      assert.equal(++seen,spec.probes,path);
      assert.equal(count,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.strings1,path);
      assert.equal(args[1],ctx.strings2,path);
      frozenTemplate(path,localProto,args[0],["1234"]);
      frozenTemplate(path,foreignProto,args[1],["1234"]);
      identity(path,args[0],args[1],false);
      return Reflect.apply(target,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,1,path);
    assert.equal(seen,spec.probes,path);
    clean();
    for (const name of names) assert.equal(name in global,false,path);
    expectData(path,ctx,"other",global,true,true,false);
    expectData(path,ctx,"strings1",ctx.strings1,true,true,false);
    expectData(path,ctx,"strings2",ctx.strings2,true,true,false);
    expectData(path,ctx,"eval",localEval,true,false,true);
    expectData(path,global,"eval",intrinsic,true,false,true);
  };
}
export const templateCacheRealm = makeObserver(cases,monitor);
