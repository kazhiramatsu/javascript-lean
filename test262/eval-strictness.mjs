import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/block-decl-eval-source-is-strict-nostrict.js",{"sha256":"987be62b9b5923c4025bbce9d505797f2d1a0fb90f40c8aada9992b98deddef6","kind":"block","profile":"evalStrictnessSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/block-decl-eval-source-is-strict-onlystrict.js",{"sha256":"a575a4e2a4a831af1cf00812a6afadcb5e60db7f6335be1f22f69f6f9e507ca1","kind":"block","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/block-decl-onlystrict.js",{"sha256":"e591466c90df74df00af5b42885cda9a6abe773bb1317a784093b66252225a0b","kind":"block","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/strictness-override.js",{"sha256":"8aca929b8fae3aa988796e84a000594af452aaba65bf9d04875a97ab26f1feac","kind":"throw","profile":"evalStrictness","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-case-decl-eval-source-is-strict-nostrict.js",{"sha256":"fb61dec3990fb7cdc6e9eef5d8c7a25bf12b7fb1fbc94763a7ffdf4ae8fbd206","kind":"case","profile":"evalStrictnessSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-case-decl-eval-source-is-strict-onlystrict.js",{"sha256":"b9186914bc4fa147f9158a276970a4c9cf26070b95650fdd834d10a80a7d8288","kind":"case","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-case-decl-onlystrict.js",{"sha256":"093e49c9ff45b21a2be67ea5fe41fbeaaa0cb5502fac7854cff572420e1d41c2","kind":"case","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-dflt-decl-eval-source-is-strict-nostrict.js",{"sha256":"0910647cb5d05f24e4e2dedce018dde3263357b40f4d26164bf929fd54496b50","kind":"default","profile":"evalStrictnessSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-dflt-decl-eval-source-is-strict-onlystrict.js",{"sha256":"926dc67bea61e46fb73bb30695637532d88139c02a9b8d0000e266e82fdc7fb2","kind":"default","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/switch-dflt-decl-onlystrict.js",{"sha256":"79686da6f0c096fdf08dbbeafa2b1bc39fd2a8d2b377737d199c426962b8929c","kind":"default","profile":"evalStrictnessStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/always-non-strict.js",{"sha256":"236722a95a26ae37d89b5a2ae1ee32fa5936cadb8c40a1e36ec381bdc16cd48c","kind":"indirect","profile":"evalStrictnessStrict","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/block-decl-strict.js",{"sha256":"0ec6f37a3784ab96d8124ed5dfbae112273bb586f6559ef8e3059481c72423b2","kind":"block","profile":"evalStrictness","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/switch-case-decl-strict.js",{"sha256":"cfc3ad9c99a6b1ce11ee89994ee22e04c5c9ff1fd5205679d8aafd78eaedf879","kind":"case","profile":"evalStrictness","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/switch-dflt-decl-strict.js",{"sha256":"2badf357317066a876d99eb5be0fe0416e3c71dd9254216e872d95e6dacf04b5","kind":"default","profile":"evalStrictness","dynamic":true,"direct":false}],
]);

const profiles = new Map([
  ["evalStrictness",{flags:[],modes:["sloppy","strict"]}],
  ["evalStrictnessSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["evalStrictnessStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function watch(ctx,path,spec) {
  const expected = spec.kind === "indirect" ? [1,2,3] :
    [spec.kind === "block" ? "use strict" : undefined];
  let n = 0;
  ctx.eval = new Proxy(ctx.eval,{apply(fn,receiver,args) {
    assert.equal(receiver,undefined,path);
    assert.equal(args.length,1,path);
    assert.equal(typeof args[0],"string",path);
    assert.ok(n < expected.length,path);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(result,expected[n++],path);
    return result;
  }});
  return result => {
    assert.equal(n,expected.length,path);
    assert.equal(result,undefined,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const Expected = ctx.ReferenceError, intrinsic = ctx.eval;
  const clean = noFailure(ctx,path);
  const throws = orderedThrows(ctx,path,Expected,() => {});
  const count = spec.kind === "indirect";
  const write = spec.kind === "throw";
  const calls = count ? [[1,1],[2,2],[3,3]] : write ? [] : [[Expected,Expected]];
  const check = sameChecks(ctx,path,calls);
  const names = ["f","exception","err","count","static","unresolvable"];
  for (const key of names) assert.equal(key in ctx,false,path);
  return completion => {
    clean();
    check();
    throws(Number(write));
    assert.equal(completion,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    const data = new Map();
    if (count) {
      data.set("count",[3,false]);
      data.set("static",[undefined,true]);
      data.set("unresolvable",[null,true]);
    } else if (!write) {
      assert.equal(Object.getPrototypeOf(ctx.err),Expected.prototype,path);
      assert.equal(ctx.err.constructor,Expected,path);
      data.set("err",[ctx.err,false]);
    }
    for (const key of names) {
      if (!data.has(key)) assert.equal(key in ctx,false,path);
      else {
        const [value,configurable] = data.get(key);
        expectData(path,ctx,key,value,true,true,configurable);
      }
    }
    if (!spec.direct) trace(row,mode,spec,source,other => watch(other,path,spec));
  };
}
export const evalStrictness = makeObserver(select(cases,"evalStrictness"),monitor);
export const evalStrictnessSloppy = makeObserver(select(cases,"evalStrictnessSloppy"),monitor);
export const evalStrictnessStrict = makeObserver(select(cases,"evalStrictnessStrict"),monitor);
