import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

import { orderedThrows } from "./eval-syntax.mjs";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/eval-code/direct/non-definable-function-with-function.js",{"sha256":"0a2b5919d0f5893f0f6a6ae49d6d586ad6a8cbec0c27c2a5d2f110f7606c52fc","kind":"beforeFn","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/non-definable-function-with-variable.js",{"sha256":"48d53efdde64de46e46778ad9a3aaa8bb4379948f460b945571a268ba4681320","kind":"beforeVar","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/non-definable-global-function.js",{"sha256":"515e39d6b9bd01407a636b89f7f831a530d0985cd5280e7f5e9d6587eea2a2a8","kind":"nan","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/non-definable-global-generator.js",{"sha256":"e0ef5f25961fd404e7e1e3ccf77e1702b5c53483d5c9e93dfb23196481a27217","kind":"star","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/non-definable-global-var.js",{"sha256":"29f495c4420e00182306c0a9906cd2611394b3afa1db52b7841607c3000ebdd3","kind":"sealed","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-gloabl-lex-strict-caller.js",{"sha256":"d08a2ba66caf02bfad3a21125f69d222fbc6db9f662abc9b1d2569f2f9c4b1d6","kind":"global","profile":"evalPreflightStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-global-lex-strict-source.js",{"sha256":"58a52d752268ed0e5ed1d141fe13aad6b0f7e56043e888370d4081a15723d23a","kind":"globalStrict","profile":"evalPreflight","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-lower-lex-non-strict.js",{"sha256":"4dea4157a8ae965b1298592e3f2b556f38e983d8bd0cd594116c0289d14c59c2","kind":"localCatch","profile":"evalPreflightSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-lower-lex-strict-caller.js",{"sha256":"2734f1261072948b6c2bb11fa57d156e82338511e52e3b722c9809df3bb429b0","kind":"local","profile":"evalPreflightStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/var-env-lower-lex-strict-source.js",{"sha256":"ffff52b573b3270b5d15c07da20a63062ca37bfe0c76b63070d1e2f4be12043a","kind":"localStrict","profile":"evalPreflight","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/non-definable-function-with-function.js",{"sha256":"2450ea5804b3baf45ae0cbb19c07f537d1891179dfade7211411963cff06a921","kind":"aroundFn","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/non-definable-function-with-variable.js",{"sha256":"d60c45d06003eb317a38414785f14d2d21e63f3b2d7ea57f36ebfe6f42b66791","kind":"aroundVar","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/non-definable-global-function.js",{"sha256":"7270b912abc8428efd826bfe9dc098dd963ba878623ea2a80961903d6fc0626a","kind":"throws","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/non-definable-global-generator.js",{"sha256":"ca08b70986c89729f5e6ac6cc8d6dbb965ba00fcbb7a9106627125d58950a83b","kind":"throwsStar","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/non-definable-global-var.js",{"sha256":"a73e08fad3d88b9ad790da92bbf255365cdbd6d348759e64f1caf26f0256d058","kind":"throwsSealed","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-global-lex-non-strict.js",{"sha256":"8e1e59dfdc7776dcb5c08346ee39b788c0991a965b384913813a2af4741dd23a","kind":"globalCatch","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-global-lex-strict.js",{"sha256":"3459490699e2dec16643f7f9148efec1a62e221b244596fabb541d5a63360bf2","kind":"otherStrict","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-lower-lex-non-strict.js",{"sha256":"881e659163446da4a4973ca76b89b15bd88cf43de063ebec6cafba4ae1e0839d","kind":"creates","profile":"evalPreflight","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/var-env-lower-lex-strict.js",{"sha256":"977c83e96ba71e1270ff2cd987d7378beac5d6d4399c2ab4989042bfc2a76ccc","kind":"otherLocalStrict","profile":"evalPreflight","dynamic":true,"direct":false}],
]);

const profiles = new Map([
  ["evalPreflight",{flags:[],modes:["sloppy","strict"]}],
  ["evalPreflightSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["evalPreflightStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

// These cases require separate observation of publication on failure.
export const publicationCases = Object.freeze([...cases]
  .filter(([,s]) => ["beforeFn","beforeVar","aroundFn","aroundVar"].includes(s.kind))
  .map(([path,s]) => Object.freeze({path,...s})));

const names = ["shouldNotBeDefined","shouldNotBeDefined1","shouldNotBeDefined2",
  "unlikelyVariableName","nonExtensible","x","error","caught","err","e"];
const has = (kind,...ks) => ks.includes(kind);
function checkError(path,error,Expected) {
  assert.equal(Object.getPrototypeOf(error),Expected.prototype,path);
  assert.equal(error.constructor,Expected,path);
}

function inspect(ctx,path,{kind},extra) {
  const evaluation = ctx.eval, Type = ctx.TypeError, Syntax = ctx.SyntaxError;
  const clean = noFailure(ctx,path);
  const sealed = has(kind,"sealed","throwsSealed");
  const before = has(kind,"beforeFn","beforeVar");
  const around = has(kind,"aroundFn","aroundVar");
  const helper = has(kind,"throws","throwsStar","throwsSealed","localCatch");
  const catches = has(kind,"nan","star","sealed");
  const globalCatch = kind === "globalCatch";
  const Expected = has(kind,"localCatch","globalCatch") ? Syntax : Type;
  const expectedResult = has(kind,"globalStrict","localStrict","otherStrict","otherLocalStrict")
    ? "use strict" : undefined;
  const absent = () => {
    for (const name of names) assert.equal(name in ctx,false,path);
    expectData(path,ctx,"NaN",NaN,false,false,false);
  };
  absent();
  assert.equal(Object.isExtensible(ctx),true,path);

  let assertions = 0, different = 0, received, thrown, attempts = 0, observed;
  ctx.assert = new Proxy(ctx.assert,{apply(fn,self,args) {
    assert.ok(catches,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],true,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assertions++;
    return result;
  }});
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{apply(fn,self,args) {
    assert.ok(globalCatch,path);
    assert.equal(different,0,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.caught,path);
    assert.equal(args[1],undefined,path);
    checkError(path,args[0],Syntax);
    received = args[0];
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    different++;
    return result;
  }});
  const same = sameChecks(ctx,path,before ? [[undefined,undefined]] : around ?
    [[undefined,undefined,"declaration preceding"],[undefined,undefined,"declaration following"]] :
    globalCatch ? [[Syntax,Syntax]] : []);
  if (globalCatch) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
      assert.equal(different,1,path);
      assert.equal(received,ctx.caught,path);
      return Reflect.apply(fn,self,args);
    }});
  }
  const done = orderedThrows(ctx,path,Expected,e => { thrown = e; });
  if (extra) {
    // Indirect calls only. Never interpose on an intrinsic direct eval.
    ctx.eval = new Proxy(evaluation,{apply(fn,self,args) {
      assert.equal(self,undefined,path);
      assert.equal(attempts++,0,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      let result;
      try { result = Reflect.apply(fn,self,args); }
      catch (error) {
        checkError(path,error,Expected);
        observed = error;
        throw error;
      }
      assert.equal(result,expectedResult,path);
      return result;
    }});
  }
  return result => {
    clean();
    same();
    done(helper ? 1 : 0);
    assert.equal(result,expectedResult,path);
    assert.equal(assertions,catches ? 1 : 0,path);
    assert.equal(different,globalCatch ? 1 : 0,path);
    const expected = new Map();
    if (sealed) expected.set("nonExtensible",true);
    if (catches) {
      checkError(path,ctx.error,Type);
      expected.set("error",ctx.error);
    }
    if (globalCatch) expected.set("caught",received);
    if (kind === "creates") expected.set("x",undefined);
    assert.equal(Object.isExtensible(ctx),!sealed,path);
    expectData(path,ctx,"NaN",NaN,false,false,false);
    for (const key of names) {
      if (expected.has(key)) expectData(path,ctx,key,expected.get(key),true,true,key === "x");
      else assert.equal(key in ctx,false,path);
    }
    if (has(kind,"global","globalStrict","globalCatch","otherStrict")) {
      assert.equal(new Script("x").runInContext(ctx,{timeout:1000}),undefined,path);
    }
    if (extra) {
      assert.equal(attempts,1,path);
      assert.equal(Boolean(observed),around || helper || globalCatch,path);
      if (helper) assert.equal(observed,thrown,path);
      if (globalCatch) assert.equal(observed,received,path);
    } else assert.equal(ctx.eval,evaluation,path);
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
export const evalPreflight = makeObserver(select(cases,"evalPreflight"),monitor);
export const evalPreflightSloppy = makeObserver(select(cases,"evalPreflightSloppy"),monitor);
export const evalPreflightStrict = makeObserver(select(cases,"evalPreflightStrict"),monitor);
