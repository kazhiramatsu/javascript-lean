import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/parse-failure-1.js",{"sha256":"b5d746c26b7b37a6229d0898d2a9c8be82e9e9546132e80ca446f6e6332dcce3","kind":"caughtX","profile":"evalSyntax","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/parse-failure-2.js",{"sha256":"4d257f0ccfc3dff5fcd79abd991e67104778b1720bd078572cfb68f96b0506b1","kind":"assertX","profile":"evalSyntax","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/parse-failure-3.js",{"sha256":"491de7009a0ec92b36f736cba2764b650cb770074f880a0447720049ea6f0ce3","kind":"caughtContinue","profile":"evalSyntax","dynamic":true,"direct":true,"probes":2}],
  ["test/language/eval-code/direct/parse-failure-4.js",{"sha256":"af1c6afad3d08d10b0a1e1649adea4344497b24ace77782a43833f78a5a4921c","kind":"caughtBreak","profile":"evalSyntax","dynamic":true,"direct":true,"probes":2}],
  ["test/language/eval-code/direct/parse-failure-5.js",{"sha256":"a8ef71718ed401504767400ebec34e0928f251887d64156f2949231909e5cafc","kind":"caughtReturn","profile":"evalSyntax","dynamic":true,"direct":true,"probes":2}],
  ["test/language/eval-code/direct/parse-failure-6.js",{"sha256":"eb2bf3f3e4165698eb6af791acccec9863e3ecdc12b200d3abe5e35e4bbf1f91","kind":"assertFor","profile":"evalSyntax","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/indirect/parse-failure-1.js",{"sha256":"47e9b42a13d66ac2794b135f5bab6ef3f18161c492ad5b779a2002ef4a1d2e01","kind":"assertX","profile":"evalSyntax","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/parse-failure-3.js",{"sha256":"a71ed0c58a9a1a3c551eb7434032c367d4145d4fee840083b66b90d9c9bf377e","kind":"assertContinue","profile":"evalSyntax","dynamic":true,"direct":false,"probes":2}],
  ["test/language/eval-code/indirect/parse-failure-4.js",{"sha256":"d24feb17ced8c8f3488e95da02c2205c3a4fe3be9629f3e91ca80022901a3517","kind":"assertBreak","profile":"evalSyntax","dynamic":true,"direct":false,"probes":2}],
  ["test/language/eval-code/indirect/parse-failure-5.js",{"sha256":"d04598b91a696035362b65dbe4d9a8d2051cba497d6b4c1fab24ee2e882a8938","kind":"assertReturn","profile":"evalSyntax","dynamic":true,"direct":false,"probes":2}],
  ["test/language/eval-code/indirect/parse-failure-6.js",{"sha256":"cd71e95c846f283799800466fdae4a61b4bb4393399661b43ae2a6f3b42699c5","kind":"assertFor","profile":"evalSyntax","dynamic":true,"direct":false,"probes":1}],
]);


const profiles = new Map([["evalSyntax",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

// Shared with the direct strictness harness. Forward the original callback
// and rethrow the very same value for the original assert.throws to check.
export function orderedThrows(ctx,path,Expected,observe) {
  let calls = 0, errors = 0, completions = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,receiver,args) {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],Expected,path);
    assert.equal(typeof args[1],"function",path);
    const callback = new Proxy(args[1],{apply(closure,self,actual) {
      assert.equal(actual.length,0,path);
      calls++;
      try { return Reflect.apply(closure,self,actual); }
      catch (error) {
        assert.equal(Object.getPrototypeOf(error),Expected.prototype,path);
        assert.equal(error.constructor,Expected,path);
        observe(error);
        errors++;
        throw error;
      }
    }});
    const result = Reflect.apply(fn,receiver,[Expected,callback]);
    assert.equal(result,undefined,path);
    completions++;
    return result;
  }});
  return n => {
    assert.equal(calls,n,path);
    assert.equal(errors,n,path);
    assert.equal(completions,n,path);
  };
}

function expectedOrder(spec) {
  if (spec.kind === "assertReturn") return ["catch","throws"];
  return Array(spec.probes).fill(spec.kind.startsWith("caught") ? "catch" : "throws");
}

function observe(ctx,path,spec,supplementary) {
  const Expected = ctx.SyntaxError, evalFunction = ctx.eval;
  const clean = noFailure(ctx,path), checked = sameChecks(ctx,path,[]);
  const errors = new Set();
  const full = expectedOrder(spec);
  const order = supplementary ? full : full.filter(x => x === "throws");
  function event(kind,error) {
    assert.equal(kind,order[errors.size],path);
    assert.equal(Object.getPrototypeOf(error),Expected.prototype,path);
    assert.equal(error.constructor,Expected,path);
    assert.ok(!errors.has(error),path);
    errors.add(error);
  }
  const throws = orderedThrows(ctx,path,Expected,error => event("throws",error));
  if (supplementary) {
    const intrinsic = Expected[Symbol.hasInstance];
    Object.defineProperty(Expected,Symbol.hasInstance,{configurable:true,value(error) {
      assert.equal(this,Expected,path);
      const b = Reflect.apply(intrinsic,this,[error]);
      assert.equal(b,true,path);
      event("catch",error);
      return b;
    }});
  }
  const globals = ["i","j","f","x","e","value"];
  for (const key of globals) assert.equal(key in ctx,false,path);
  return result => {
    clean();
    checked();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evalFunction,path);
    throws(full.filter(x => x === "throws").length);
    assert.equal(errors.size,order.length,path);
    const expected = new Map();
    if (spec.kind === "assertX" || spec.kind === "caughtX") expected.set("x",undefined);
    if (spec.kind === "caughtContinue" || spec.kind === "caughtBreak") {
      expected.set("i",0);
      expected.set("j",0);
    }
    if (spec.kind === "caughtReturn") {
      assert.equal(typeof ctx.f,"function",path);
      expectData(path,ctx.f,"name","f",false,false,true);
      expectData(path,ctx.f,"length",0,false,false,true);
      expected.set("f",ctx.f);
    }
    if (spec.kind === "assertReturn") expected.set("value",undefined);
    for (const key of globals) {
      if (expected.has(key)) expectData(path,ctx,key,expected.get(key),true,true,false);
      else assert.equal(key in ctx,false,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = observe(ctx,row.path,spec,false);
  return result => {
    done(result);
    if (expectedOrder(spec).includes("catch")) {
      trace(row,mode,spec,source,other => observe(other,row.path,spec,true));
    }
  };
}
export const evalSyntax = makeObserver(select(cases,"evalSyntax"),monitor);
