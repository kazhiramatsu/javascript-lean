import { Script } from "node:vm";
import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/object/scope-gen-meth-param-rest-elem-var-close.js",{"sha256":"93c17d46faa00ecaf6f04811129913f993209e7e4ae220207ac187d109d115a0","kind":"body","profile":"literalParamsSloppy","dynamic":true,"shape":"method","generator":true}],
  ["test/language/expressions/object/scope-gen-meth-param-rest-elem-var-open.js",{"sha256":"6f10540a3a75a316729fe65e2f396f032d96aacbe71a8841a161b27b229908f0","kind":"early","profile":"literalParamsSloppy","dynamic":true,"shape":"method","generator":true}],
  ["test/language/expressions/object/scope-meth-param-rest-elem-var-close.js",{"sha256":"0c1c9f35c1996f58af69f8e4ea587c210f7df6686dd4a12acb0cadd28488f167","kind":"body","profile":"literalParamsSloppy","dynamic":true,"shape":"method","generator":false}],
  ["test/language/expressions/object/scope-meth-param-rest-elem-var-open.js",{"sha256":"0fc352e5f3674c6e8add9928590777f3b62a4ea2e2270a254a73d6dad64e5e87","kind":"early","profile":"literalParamsSloppy","dynamic":true,"shape":"method","generator":false}],
  ["test/language/expressions/arrow-function/scope-param-rest-elem-var-close.js",{"sha256":"8694d7578a9aede24be68d7cc0422055e1b2e99515e80eab421b000a1592aee6","kind":"body","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"arrow","generator":false}],
  ["test/language/expressions/arrow-function/scope-param-rest-elem-var-open.js",{"sha256":"059aa15baa59952c681ab376c4520bafb48521ef4dbfa86796786d0fbed2510d","kind":"early","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"arrow","generator":false}],
  ["test/language/expressions/function/param-dflt-yield-non-strict.js",{"sha256":"063c4e94eb1070cb87151f26b1117ede5cfee919463060768725292c96252942","kind":"yield","profile":"ordinaryParameterSloppy","shape":"expression","generator":false}],
  ["test/language/expressions/function/scope-param-rest-elem-var-close.js",{"sha256":"a9192db9e84a4e4826539488bd356490310b50f4560e999e99e64a6bcc1af018","kind":"body","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"expression","generator":false}],
  ["test/language/expressions/function/scope-param-rest-elem-var-open.js",{"sha256":"bd7ca36107a9987476c3497262eeed75d8cba84405a946f050d41b82b5f12e51","kind":"early","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"expression","generator":false}],
  ["test/language/expressions/generators/scope-param-rest-elem-var-close.js",{"sha256":"b3bac55d5eef13591527e19e75c001e7a15604223814d2a8fdce8f71e4d0ef8c","kind":"body","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"expression","generator":true}],
  ["test/language/expressions/generators/scope-param-rest-elem-var-open.js",{"sha256":"4c9f0c0ac7e0feabb5a471dfe01855f3bd66e309e6f01508d5b696652cfc1406","kind":"early","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"expression","generator":true}],
  ["test/language/statements/function/param-dflt-yield-non-strict.js",{"sha256":"91c4deca9f13d0f78e626e03aa8fe024cb8d78be9a6c44cbeaf5b4ada5667f42","kind":"yield","profile":"ordinaryParameterSloppy","shape":"declaration","generator":false}],
  ["test/language/statements/function/scope-param-rest-elem-var-close.js",{"sha256":"0d44e13829f555a5bf08327cbe639dbec1ec628144188e3de4ef2ea4965a2ef1","kind":"body","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"declaration","generator":false}],
  ["test/language/statements/function/scope-param-rest-elem-var-open.js",{"sha256":"0c957877eea8f8791a82bb3f11c3ad218640382e27d751e8c4bc9146e6ee8373","kind":"early","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"declaration","generator":false}],
  ["test/language/statements/generators/scope-param-rest-elem-var-close.js",{"sha256":"929be78f0fd82de3f3d6346c21a6702387a3be8938892735d337e0c411717a12","kind":"body","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"declaration","generator":true}],
  ["test/language/statements/generators/scope-param-rest-elem-var-open.js",{"sha256":"a59a8959d711701c4daf4d7433b8e54f0d9ceb43dd1a7e395a24c6d2c71117d6","kind":"early","profile":"ordinaryParameterSloppy","dynamic":true,"shape":"declaration","generator":true}],
]);


const profiles = new Map([
  ["ordinaryParameterSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["literalParamsSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]);
const {permitsEval,verifyEval,requireSource,trace} = pinned(cases,profiles);
export {permitsEval,verifyEval};

const protocol = new Script("Object.getPrototypeOf((function* () {}).prototype)");
function generatorWatch(ctx,path,spec) {
  // This second realm observes the suspension point without changing
  // the consumer, callable bodies or source of the primary comparison.
  const proto = protocol.runInContext(ctx,{timeout:1000});
  const desc = Object.getOwnPropertyDescriptor(proto,"next");
  const root = ctx.Object.prototype;
  let seen = 0;
  const next = new Proxy(desc.value,{apply(fn,receiver,args) {
    assert.equal(++seen,1,path);
    assert.equal(args.length,0,path);
    if (spec.kind === "yield") assert.equal(ctx.paramValue,undefined,path);
    else if (spec.kind === "body") {
      assert.equal(typeof ctx.probeParam,"function",path);
      assert.equal(ctx.probeBody,undefined,path);
    } else {
      assert.equal(typeof ctx.probe1,"function",path);
      assert.equal(typeof ctx.probe2,"function",path);
    }
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(Object.getPrototypeOf(result),root,path);
    expectData(path,result,"done",true,true,true,true);
    expectData(path,result,"value",undefined,true,true,true);
    if (spec.kind === "yield") assert.equal(ctx.paramValue,23,path);
    if (spec.kind === "body") assert.equal(typeof ctx.probeBody,"function",path);
    return result;
  }});
  Object.defineProperty(proto,"next",{...desc,value:next});
  return result => {
    assert.equal(seen,1,path);
    assert.equal(result,undefined,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  const clean = noFailure(ctx,path), proto = ctx.Function.prototype;
  const checks = sameChecks(ctx,path,k === "yield" ?
    [[23,23]] : [["inside","inside"],["inside","inside"]]);
  const global = (name,value) => expectData(path,ctx,name,value,true,true,false);
  const missing = name => assert.equal(name in ctx,false,path);
  const fn = (name,ordinary) => {
    const f = ctx[name];
    global(name,f);
    assert.equal(typeof f,"function",path);
    if (ordinary) assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",0,false,false,true);
    return f;
  };
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    for (const id of ["_","__","arguments"]) missing(id);
    if (k === "yield") {
      global("paramValue",23);
      global("yield",23);
      fn("g",false);
      missing("f");
      missing("x");
    } else {
      global("x","outside");
      const a = fn(k === "body" ? "probeParam" : "probe1",true);
      const b = fn(k === "body" ? "probeBody" : "probe2",true);
      assert.notEqual(a,b,path);
      if (spec.shape === "method") missing("m");
      if (spec.shape === "declaration") {
        fn(spec.generator ? "g" : "f",!spec.generator);
        missing(spec.generator ? "f" : "g");
      } else {
        missing("f");
        missing("g");
      }
    }
    if (k === "yield" || spec.generator) {
      trace(row,mode,spec,source,other => generatorWatch(other,path,spec));
    }
  };
}
export const ordinaryParameterSloppy = makeObserver(select(cases,"ordinaryParameterSloppy"),monitor);
export const literalParamsSloppy = makeObserver(select(cases,"literalParamsSloppy"),monitor);
