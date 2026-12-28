import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { pinned, select } from "./function-checked.mjs";
import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/expressions/arrow-function/arrow/binding-tests-1.js",{"sha256":"8fdaab321dd3fb9281ee3a0cea11a0935f10b10d5b699ee7a6f6459c75c659db","kind":"evalOuter","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":true}],
  ["test/language/expressions/arrow-function/arrow/binding-tests-2.js",{"sha256":"8fdaab321dd3fb9281ee3a0cea11a0935f10b10d5b699ee7a6f6459c75c659db","kind":"evalOuter","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":true}],
  ["test/language/expressions/arrow-function/arrow/binding-tests-3.js",{"sha256":"f863b06da48490f5769bb5e18f0e4e4e592da108ed511ecf8f6460e8c8d7602d","kind":"evalInner","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":true}],
  ["test/language/expressions/arrow-function/arrow/capturing-closure-variables-1.js",{"sha256":"ab105605b61012ae8ba88cc2d0e69d2c6227f1ce4835a883056646032b89d551","kind":"assigned","probes":1,"profile":"arrowEnvironment","dynamic":true}],
  ["test/language/expressions/arrow-function/arrow/capturing-closure-variables-2.js",{"sha256":"a8c84b9d00b453683e12e4b9c524683a5dccdbb0506439c5fe1716b25b4c3dcc","kind":"with","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":false}],
  ["test/language/expressions/arrow-function/non-strict.js",{"sha256":"7f15cbcf0b423168d4b32177c977a5729963e0fb98bbecaae6388fabda73bbb8","kind":"sloppy","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":false}],
  ["test/language/expressions/arrow-function/param-dflt-yield-id-non-strict.js",{"sha256":"d092280741aede308e76dd4e704e0a4c28ebe1a010e91cb10976de13f29760ab","kind":"yield","probes":1,"profile":"arrowEnvironmentSloppy","dynamic":false}],
  ["test/language/expressions/arrow-function/strict.js",{"sha256":"12acfc513670824fcf9faa38138d5efdb73f44edb8fcd1385b2fe6fe4105868e","kind":"strict","probes":2,"profile":"arrowEnvironmentStrict","dynamic":false}],
]);


const profiles = new Map([
  ["arrowEnvironment",{flags:[],modes:["sloppy","strict"]}],
  ["arrowEnvironmentSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["arrowEnvironmentStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
const {verifyEval,permitsEval,requireSource} = pinned(cases,profiles);
export {verifyEval,permitsEval};

const all = ["foo","a","af","f","yield","paramValue","x","_"];
function checks(kind,global) {
  switch (kind) {
    case "evalOuter": case "evalInner":
      return [[global,global,"This binding initialization was incorrect for arrow capturing this from closure."]];
    case "assigned": case "with":
      return [[10,10,"Closure variable was captured incorrectly."]];
    case "sloppy": return [[1,1]];
    case "strict": return [["undefined","undefined"]];
    case "yield": return [[23,23]];
    default: assert.fail(kind);
  }
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, {kind} = spec;
  const global = ctx.globalThis, evalFn = ctx.eval;
  const fnProto = ctx.Function.prototype, objProto = ctx.Object.prototype;
  const before = ctx.ReferenceError;
  for (const name of all) assert.equal(name in ctx,false,path);
  const clean = noFailure(ctx,path);
  const caught = orderedThrows(ctx,path,before,() => {
    assert.equal(kind,"strict",path);
    assert.equal("foo" in ctx,false,path);
    assert.equal("af" in ctx,false,path);
  });
  const complete = sameChecks(ctx,path,checks(kind,global));
  const checkFunction = (f,name,length) => {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",length,false,false,true);
    if (name === "foo") {
      expectData(path,f,"prototype",f.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(f.prototype),objProto,path);
      expectData(path,f.prototype,"constructor",f,true,false,true);
    } else {
      assert.equal(Object.hasOwn(f,"prototype"),false,path);
    }
  };
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evalFn,path);
    assert.equal(ctx.ReferenceError,before,path);
    assert.equal(ctx.globalThis,global,path);
    clean();
    caught(kind === "strict" ? 1 : 0);
    complete();
    const vars = new Map();
    if (kind === "sloppy") {
      checkFunction(ctx.af,"af",1);
      vars.set("af",ctx.af);
      expectData(path,ctx,"foo",1,true,true,true);
    } else if (kind === "yield") {
      checkFunction(ctx.f,"f",0);
      vars.set("f",ctx.f);
      vars.set("yield",23);
      vars.set("paramValue",23);
    } else if (kind !== "strict") {
      checkFunction(ctx.foo,"foo",0);
      vars.set("foo",ctx.foo);
      if (kind === "assigned") vars.set("a",10);
    }
    const declared = all.filter(x => x !== "foo" || kind !== "sloppy");
    bindings(ctx,path,declared,vars);
    for (const name of declared) {
      if (!vars.has(name)) assert.equal(name in ctx,false,path);
    }
  };
}

export const arrowEnvironment = makeObserver(select(cases,"arrowEnvironment"),monitor);
export const arrowEnvironmentSloppy = makeObserver(select(cases,"arrowEnvironmentSloppy"),monitor);
export const arrowEnvironmentStrict = makeObserver(select(cases,"arrowEnvironmentStrict"),monitor);
