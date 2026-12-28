import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

import { Script } from "node:vm";

const cases = new Map([
  ["test/language/eval-code/direct/global-env-rec-catch.js",{"sha256":"ae81311388b1f824f81a19e6501d70513a13516949f4314978003f659f1ae7ba","kind":"catch","profile":"evalScopes","dynamic":true,"direct":true,"name":"__10_4_2_1_3"}],
  ["test/language/eval-code/direct/global-env-rec-eval.js",{"sha256":"5beb33644639ab6b42b653da26cb3ecb654b0acb702dafc941b7bc4f1e2ec5ee","kind":"eval","profile":"evalScopes","dynamic":true,"direct":true,"name":"__10_4_2_1_5"}],
  ["test/language/eval-code/direct/global-env-rec-fun.js",{"sha256":"627d9b0952d0503e0b2524167941faf63b4cc18a76c5f36eb0a8d61a34203895","kind":"function","profile":"evalScopes","dynamic":true,"direct":true,"name":"__10_4_2_1_2"}],
  ["test/language/eval-code/direct/global-env-rec-with.js",{"sha256":"4dd8f3e5db0a4b23abeff4f2695ca059cddd3d61a2a5b334ca8e389e6d55f91c","kind":"with","profile":"evalScopesSloppy","dynamic":true,"direct":true,"name":"__10_4_2_1_4"}],
  ["test/language/eval-code/direct/global-env-rec.js",{"sha256":"9c3fa52d4b9d6ebf0e509eb4d5026e38d50303cc5041f19af7bd2f4f02f73bbe","kind":"functionLocal","profile":"evalScopes","dynamic":true,"direct":true,"name":"__10_4_2_1_1_1"}],
  ["test/language/eval-code/direct/lex-env-heritage.js",{"sha256":"9a29cbfdc4aead7a86094c398bfd0c53805acd540c373942e4e0fa74d546709b","kind":"heritage","profile":"evalScopes","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/this-value-func-non-strict.js",{"sha256":"855f8ca14f893ecc8f3e014b76ce8f23bc1602ecf945446d4ac213f0771ea340","kind":"receiver","profile":"evalScopesSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/this-value-func-strict-caller.js",{"sha256":"838b126a6087648dafc87ac78e44d3546cc3658a90cd67632dfb583a64a4267a","kind":"receiver","profile":"evalScopesStrict","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/this-value-func-strict-source.js",{"sha256":"7f05b94ebc81960a8bfc5f5da7b6fcee1896c44b85f736a6ebc19e014db64d0d","kind":"receiver","profile":"evalScopesSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/direct/this-value-global.js",{"sha256":"ca77c1d103f7ca15fb2004398dd578bb5ddb213a5d4618cb94a95c78fc6b03df","kind":"receiverGlobal","profile":"evalScopes","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/global-env-rec-catch.js",{"sha256":"fe6dad6a7cbe33e26e45ea32597f75485ebebb506ba6fc905fa1abc4a21699ce","kind":"catch","profile":"evalScopes","dynamic":true,"direct":false,"name":"__10_4_2_1_3"}],
  ["test/language/eval-code/indirect/global-env-rec-eval.js",{"sha256":"c27b98ae622f2ab1cce22b893bf5fe4e158fb30b17cc12eb1f5e45d1fb0b8565","kind":"eval","profile":"evalScopes","dynamic":true,"direct":false,"name":"__10_4_2_1_5"}],
  ["test/language/eval-code/indirect/global-env-rec-fun.js",{"sha256":"1441499ee101a37ca5f95354702b28d206293e946a55ccd00cb5ee0988346da9","kind":"function","profile":"evalScopes","dynamic":true,"direct":false,"name":"__10_4_2_1_2"}],
  ["test/language/eval-code/indirect/global-env-rec-with.js",{"sha256":"c8aad2a100d4a3e6c6415f7c901bbeb0be433710c8d67e75cc8d21e2fcb9ad08","kind":"with","profile":"evalScopesSloppy","dynamic":true,"direct":false,"name":"__10_4_2_1_4"}],
  ["test/language/eval-code/indirect/global-env-rec.js",{"sha256":"608c7ca4c084886b6126bf749369caa52bfcd26a77f0ca04c317a67357329ef5","kind":"functionLocal","profile":"evalScopes","dynamic":true,"direct":false,"name":"__10_4_2_1_1_1"}],
  ["test/language/eval-code/indirect/lex-env-heritage.js",{"sha256":"9b8b3997dfd4b2f4e4181f1a9e75d9b6a281b7f50d506a242ba9b7ab5f27222b","kind":"heritage","profile":"evalScopes","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/this-value-func.js",{"sha256":"b8612a41ab235a1cc0b910b15c1d32e469abd301ce68a252629a2671afe19d6f","kind":"receiver","profile":"evalScopes","dynamic":true,"direct":false}],
  ["test/language/eval-code/indirect/this-value-global.js",{"sha256":"2af074eb4e76d9eb3d682dfb1fa33e88f36bccb39651c0e44b9e27d08f83ebc8","kind":"receiverGlobal","profile":"evalScopes","dynamic":true,"direct":false}],
]);

const profiles = new Map([
  ["evalScopes",{flags:[],modes:["sloppy","strict"]}],
  ["evalScopesSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["evalScopesStrict",{flags:["onlyStrict"],modes:["strict"]}],
]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function forwarded(ctx,path,spec) {
  const expected = spec.name ? [true] : spec.kind === "heritage" ? ["outside","outside"] : [ctx];
  let calls = 0;
  ctx.eval = new Proxy(ctx.eval,{apply(fn,receiver,args) {
    assert.equal(receiver,undefined,path);
    assert.equal(args.length,1,path);
    assert.equal(typeof args[0],"string",path);
    assert.ok(calls < expected.length,path);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(result,expected[calls++],path);
    return result;
  }});
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(calls,expected.length,path);
  };
}

function bare(ctx,path,spec) {
  const args0 = spec.kind === "eval" ? [true] :
    [true,spec.direct ? "direct eval" : "indirect eval"];
  let seen = 0;
  ctx.assert = new Proxy(ctx.assert,{apply(fn,receiver,args) {
    assert.equal(receiver,undefined,path);
    assert.equal(seen++,0,path);
    assert.equal(args.length,args0.length,path);
    for (let i=0;i<args0.length;i++) assert.equal(args[i],args0[i],path);
    const result = Reflect.apply(fn,receiver,args);
    assert.equal(result,undefined,path);
    return result;
  }});
  return () => assert.equal(seen,1,path);
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, intrinsic = ctx.eval;
  const clean = noFailure(ctx,path);
  const heritage = spec.kind === "heritage";
  const value = spec.direct && spec.kind === "receiver" && mode === "strict" ? undefined : ctx;
  const word = spec.direct ? "inside" : "outside";
  const checks = spec.name ? bare(ctx,path,spec) : sameChecks(ctx,path,heritage ?
    [[word,word,"non strict mode"],[word,word,"strict mode"]] : [[value,value]]);
  const names = ["testcase","o","_eval","e","r","foo","thisValue","x","actualStrict","actualNonStrict"];
  if (spec.name) names.push(spec.name);
  for (const name of names) assert.equal(name in ctx,false,path);
  return completion => {
    clean();
    checks();
    assert.equal(completion,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    const data = new Map();
    if (spec.name) {
      data.set(spec.name,"str");
      data.set("testcase",ctx.testcase);
      assert.equal(typeof ctx.testcase,"function",path);
      expectData(path,ctx.testcase,"name","testcase",false,false,true);
      expectData(path,ctx.testcase,"length",0,false,false,true);
    } else if (heritage) {
      data.set("actualStrict",word);
      data.set("actualNonStrict",word);
      assert.equal(new Script("x").runInContext(ctx,{timeout:1000}),"outside",path);
    } else if (spec.kind === "receiver") data.set("thisValue",value);
    for (const name of names) {
      if (data.has(name)) expectData(path,ctx,name,data.get(name),true,true,false);
      else assert.equal(name in ctx,false,path);
    }
    // The outer eval in the nested test is direct, even when the inner one
    // calls an alias. Do not change any direct eval to an ordinary call.
    if (!spec.direct && spec.kind !== "eval") {
      trace(row,mode,spec,source,other => forwarded(other,row.path,spec));
    }
  };
}
export const evalScopes = makeObserver(select(cases,"evalScopes"),monitor);
export const evalScopesSloppy = makeObserver(select(cases,"evalScopesSloppy"),monitor);
export const evalScopesStrict = makeObserver(select(cases,"evalScopesStrict"),monitor);
