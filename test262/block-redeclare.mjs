import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/block-scope/syntax/function-declarations/in-statement-position-case-expression-statement-list.js",{"sha256":"88abe3f158cca8986dcac1ee53a1b70e374fd8627a0cbcf9bb48391dd922e853","kind":"selected","generated":false}],
  ["test/language/block-scope/syntax/function-declarations/in-statement-position-default-statement-list.js",{"sha256":"eb2eb379a08dda274c344910a5cda5e76a9026c7869f527d4cef49568ecf5069","kind":"fallback","generated":false}],
  ["test/language/block-scope/syntax/redeclaration-global/allowed-to-declare-function-with-function-declaration.js",{"sha256":"9ba6932fff0a9854819903218bdb7edf7e3e0606f9cc0620f78283a5d3701597","kind":"fn","generated":false}],
  ["test/language/block-scope/syntax/redeclaration-global/allowed-to-redeclare-function-declaration-with-var.js",{"sha256":"055cfe0cd25770547eb2fc4096eb72789c134a55f24a3a9c358214f7f501f0b9","kind":"fnVar","generated":false}],
  ["test/language/block-scope/syntax/redeclaration-global/allowed-to-redeclare-var-with-function-declaration.js",{"sha256":"9c8297301965d71f751e6140aab6e4f886018939d2b3f065688b85fde9fd051f","kind":"varFn","generated":false}],
  ["test/language/block-scope/syntax/redeclaration/fn-scope-var-name-redeclaration-attempt-with-var.js",{"sha256":"2b67712fb6b28a5830f650db2195892ecb741c49a238fcc4751e8af7fb0b1fa7","kind":"dormant","generated":true}],
  ["test/language/block-scope/syntax/redeclaration/inner-block-var-name-redeclaration-attempt-with-var.js",{"sha256":"ab40ced0e13d26fb38ab8aa7fc4a1fb72f5b64e69bdaeda3b089202807cbe0c5","kind":"nestedVar","generated":true}],
  ["test/language/block-scope/syntax/redeclaration/var-name-redeclaration-attempt-with-var.js",{"sha256":"2adda177a83455eb79ff31f8e1dd4619784b029a9ef730e4c8a4fa64b289028f","kind":"flatVar","generated":true}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const names = ["f","x","g"];
  for (const x of names) assert.equal(x in ctx,false,path);
  const proto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const isCase = spec.kind === "selected" || spec.kind === "fallback";
  const isVar = spec.kind === "nestedVar" || spec.kind === "flatVar";
  const name = isCase ? "g" : spec.kind === "dormant" ? "x" : "f";
  return result => {
    assert.equal(result,mode === "strict" && !isCase ? "use strict" : undefined,path);
    clean();
    const exposed = new Map();
    if (isVar) exposed.set(name,undefined);
    else if (!isCase || mode === "sloppy") {
      const f = ctx[name];
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),proto,path);
      expectData(path,f,"name",name,false,false,true);
      expectData(path,f,"length",0,false,false,true);
      expectData(path,f,"prototype",f.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
      expectData(path,f.prototype,"constructor",f,true,false,true);
      exposed.set(name,f);
    }
    bindings(ctx,path,names,exposed);
  };
}
export const blockRedeclare = makeObserver(cases,monitor);
