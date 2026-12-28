import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

import { Script } from "node:vm";
import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/lex-env-distinct-cls.js",{"sha256":"d3add354d50f23de1c67837ad3ff7e44cf22743640430e856a066e1c2ae1af0a","kind":"class","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/lex-env-distinct-const.js",{"sha256":"b4ac312dc336570a229a29308b9f3fd8f34eb88067d4fa9ee461dca2ae7b3fa7","kind":"const","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/lex-env-distinct-let.js",{"sha256":"238f2b86a2f42693297832200aa73c33a9152cd4ce3288fc440ca2115b984cdc","kind":"let","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/lex-env-no-init-cls.js",{"sha256":"27e69b0c7b975f401654f02a3044173ca572143d9756a8c029fdef4e46534c3f","kind":"tdzClass","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/lex-env-no-init-const.js",{"sha256":"7d7d161d1eb7826889b2326721ad95449362a4d4e70d7112c619b7f63e543fa0","kind":"tdzConst","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/lex-env-no-init-let.js",{"sha256":"813ec0ecf3911d9e630c666b2ef8606a6f9eab88737f2165fbffbf2cfa00e10d","kind":"tdzLet","profile":"evalLexical","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/lex-env-distinct-cls.js",{"sha256":"2a04dc1d21ee7c0bcd7797cab22917551d9781bc39b1b105705a53399a7ec55d","kind":"class","profile":"evalLexical","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/lex-env-distinct-const.js",{"sha256":"fcde6ae4f756c301436b8f6ef186dc0c2845b38b53f58f61dd4a04c7880659e4","kind":"const","profile":"evalLexical","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/lex-env-distinct-let.js",{"sha256":"be3e210ca302b4cd58ad5b4cb10a73e37b6eed89e03e803c72b7c54c5dd85a1a","kind":"let","profile":"evalLexical","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/lex-env-no-init-cls.js",{"sha256":"56e120a7c671f566b48dff1636ecc957b95284893f40ccfb1387c7a5a1d9f207","kind":"tdzClass","profile":"evalLexical","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/lex-env-no-init-const.js",{"sha256":"fead1f0c87be18ed3536a73ab0dc9870794c620513c83ab6c93c788963f67aad","kind":"tdzConst","profile":"evalLexical","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/lex-env-no-init-let.js",{"sha256":"09a98be913831b12d14fa9fe7ef9e5f8e1e8c2c2bd8dfaae956bf1c0998f5d5b","kind":"tdzLet","profile":"evalLexical","dynamic":true,"direct":false}],
]);


const profiles = new Map([["evalLexical",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function lexical(ctx) {
  return new Script("outside").runInContext(ctx,{timeout:1000});
}

function monitorBranches(ctx,path,spec,supplemental) {
  const Expected = ctx.ReferenceError;
  const early = spec.kind.startsWith("tdz");
  const order = early ? ["throws"] : ["typeof","throws","typeof","throws"];
  const clean = noFailure(ctx,path);
  const errors = new Set();
  const evaluation = ctx.eval;
  let index = 0;
  const throws = orderedThrows(ctx,path,Expected,error => {
    assert.equal(order[index++],"throws",path);
    assert.ok(!errors.has(error),path);
    errors.add(error);
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(order[index++],"typeof",path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],"undefined",path);
    assert.equal(args[1],"undefined",path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    return result;
  }});
  let seen = 0, prior;
  const results = [undefined,"use strict",undefined,"use strict"];
  if (supplemental) {
    ctx.eval = new Proxy(evaluation,{apply(fn,self,args) {
      assert.equal(self,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      if (early) {
        seen++;
        try { return Reflect.apply(fn,self,args); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),Expected.prototype,path);
          throw error;
        }
      }
      if (seen === 0) prior = lexical(ctx);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,results[seen++],path);
      assert.equal(lexical(ctx),prior,path);
      return result;
    }});
  }
  const names = ["C","x","xStrict","xNonStrict","outside"];
  for (const key of names) assert.equal(key in ctx,false,path);
  return result => {
    clean();
    throws(early ? 1 : 2);
    assert.equal(index,order.length,path);
    assert.equal(result,undefined,path);
    if (supplemental) assert.equal(seen,early ? 1 : 4,path);
    else assert.equal(ctx.eval,evaluation,path);
    for (const key of names) assert.equal(key in ctx,false,path);
    if (early) return;
    const outer = lexical(ctx);
    if (spec.kind === "class") {
      assert.equal(typeof outer,"function",path);
      expectData(path,outer,"name","outside",false,false,true);
      expectData(path,outer,"length",0,false,false,true);
      expectData(path,outer,"prototype",outer.prototype,false,false,false);
      expectData(path,outer.prototype,"constructor",outer,true,false,true);
    } else {
      assert.equal(outer,spec.kind === "let" ? 23 : null,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = monitorBranches(ctx,row.path,spec,false);
  return result => {
    done(result);
    if (!spec.direct) trace(row,mode,spec,source,other => monitorBranches(other,row.path,spec,true));
  };
}
export const evalLexical = makeObserver(select(cases,"evalLexical"),monitor);
