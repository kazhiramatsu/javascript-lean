import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/var-env-func-non-strict.js",{"sha256":"5081e1069727d8180c05579e4bc286c1156adff50fcdffd32bba30cefa99ab6b","kind":"localFn","profile":"evalVisibilitySloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-func-strict-caller-2.js",{"sha256":"bad7744f1b6fe71ae566e8bdeda5ed9c0f20f70f56476f864a4ad5ae4954351d","kind":"callerFn","profile":"evalVisibilityStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-func-strict-caller.js",{"sha256":"3ce11a8b3785f7ae2b6d323d4f425fc32ff4971b2416b7802495e354633f6104","kind":"callerNamed","profile":"evalVisibilityStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-func-strict-source.js",{"sha256":"90ae7df56ca1325c782e0ab43d0d28d8c9bc1978f869b95836ed2ced36df729c","kind":"sourceNamed","profile":"evalVisibility","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-var-non-strict.js",{"sha256":"084d9ea898b8bb4bf524467a71537872bab95ef9fc7db93832e55869a6ad50b4","kind":"shadow","profile":"evalVisibilitySloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-var-strict-caller-2.js",{"sha256":"0b21d5401be67f936bf9542b8026d4ece218372f7c764fa749075b7fc6484eaa","kind":"strictStore","profile":"evalVisibilityStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-var-strict-caller-3.js",{"sha256":"1c82495d34ac047a4e3778f481eb9094075c9142f82a52bfb5e9e67a62df1baf","kind":"readGlobal","profile":"evalVisibilityStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-var-strict-caller.js",{"sha256":"ecbd6ae9069bd2f195f8c8c5ce34cd0c6042f475633df8dd598adebfc03fbc24","kind":"readOuter","profile":"evalVisibilityStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-var-strict-source.js",{"sha256":"6cc5462aa1cbb8408302536513bdb3079a7e7b1b9110cc2d2c8c305b3da03b7a","kind":"sourceOuter","profile":"evalVisibility","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/var-env-func-non-strict.js",{"sha256":"648c1b37a651d2c9879133a9431a14b0a8d7e576925c9947ac053704df98923c","kind":"globalFn","profile":"evalVisibility","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-func-strict.js",{"sha256":"59b478a652e9e7ea662f9d2d220f1ae5243b2d97283b6f8040e409e8d867880f","kind":"privateFn","profile":"evalVisibility","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-var-non-strict.js",{"sha256":"e648932c81c7b8037d3666d9adaa9e366bdfd2ccd65852d180dd1133830f9944","kind":"splitVar","profile":"evalVisibility","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-var-strict.js",{"sha256":"14bef2f50d3c070b8e845fb951914393e51877051b4147c6ad2eae742799c6ac","kind":"privateVar","profile":"evalVisibility","dynamic":true,"direct":false}],
]);

const profiles = new Map([
  ["evalVisibility",{flags:[],modes:["sloppy","strict"]}],
  ["evalVisibilitySloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["evalVisibilityStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function values(kind) {
  switch (kind) {
    case "localFn": return [["function","function"],["undefined","undefined"]];
    case "globalFn": return [["function","function"],["function","function"]];
    case "privateFn": return [["undefined","undefined"],["undefined","undefined"]];
    case "callerFn": case "callerNamed": case "sourceNamed": return [["undefined","undefined"]];
    case "readGlobal": case "readOuter": case "sourceOuter": return [[0,0]];
    case "shadow": return [[1,1,"x"]];
    case "splitVar": return [[0,0,"x"],[1,1]];
    case "strictStore": case "privateVar": return [];
    default: assert.fail(kind);
  }
}

const names = ["x","testcase","inner","typeofInside","fun","foo","_10_4_2_1_2_fun",
  "_10_4_2_1_4_fun","_10_4_2_3_c_1_s","_10_4_2_3_c_2_s","_10_4_2_3_c_3_s",
  "_10_4_2_3_c_1_sFunc","_10_4_2_3_c_2_sFunc"];

function inspect(ctx,path,{kind},extra) {
  const evaluation = ctx.eval, Expected = ctx.ReferenceError;
  const fnProto = ctx.Function.prototype, objProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path), complete = sameChecks(ctx,path,values(kind));
  const throws = orderedThrows(ctx,path,Expected,() => {});
  let calls = 0;
  for (const name of names) assert.equal(name in ctx,false,path);
  if (extra) {
    ctx.eval = new Proxy(evaluation,{apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(self,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      if (kind === "privateVar") assert.equal("foo" in ctx,false,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,["privateFn","privateVar"].includes(kind) ? "use strict" : undefined,path);
      if (kind === "privateVar") assert.equal("foo" in ctx,false,path);
      return result;
    }});
  }
  function functionSlot(name,configurable) {
    const f = ctx[name];
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",0,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),objProto,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    expectData(path,ctx,name,f,true,true,configurable);
  }
  return result => {
    clean();
    complete();
    throws(kind === "strictStore" ? 1 : 0);
    assert.equal(result,undefined,path);
    assert.equal(calls,Number(extra),path);
    if (!extra) assert.equal(ctx.eval,evaluation,path);
    const present = new Set();
    if (["callerFn","callerNamed","sourceNamed","readGlobal","readOuter","sourceOuter","shadow"].includes(kind)) {
      present.add("testcase");
      functionSlot("testcase",false);
    }
    if (["localFn","globalFn","privateFn"].includes(kind)) {
      present.add("typeofInside");
      expectData(path,ctx,"typeofInside",kind === "privateFn" ? "undefined" : "function",true,true,false);
    }
    if (kind === "readGlobal") {
      present.add("_10_4_2_3_c_3_s");
      expectData(path,ctx,"_10_4_2_3_c_3_s",0,true,true,false);
    }
    if (kind === "globalFn") {
      present.add("fun");
      functionSlot("fun",true);
    }
    if (kind === "splitVar") {
      present.add("x");
      expectData(path,ctx,"x",1,true,true,true);
    }
    for (const key of names) if (!present.has(key)) assert.equal(key in ctx,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = inspect(ctx,row.path,spec,false);
  return result => {
    done(result);
    if (!spec.direct) trace(row,mode,spec,source,other => inspect(other,row.path,spec,true));
  };
}
export const evalVisibility = makeObserver(select(cases,"evalVisibility"),monitor);
export const evalVisibilitySloppy = makeObserver(select(cases,"evalVisibilitySloppy"),monitor);
export const evalVisibilityStrict = makeObserver(select(cases,"evalVisibilityStrict"),monitor);
