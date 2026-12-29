import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-func-skip-arguments.js",{"sha256":"907f95c793deafe992ca8240df872357878c37025a3eace99c5d9342e1fd31be","profile":"annexLocal","kind":"arguments","probes":14}],
  ["test/annexB/language/function-code/block-decl-nostrict.js",{"sha256":"a1b68e14a6e60b8fcc6afe8ec557812a89f052632a6de4c8407cff53c2d50670","profile":"annexLocal","kind":"beforeAfter","probes":2}],
  ["test/annexB/language/function-code/switch-case-decl-nostrict.js",{"sha256":"a656dd75a23a9adf29d96f09ff5672077fb0f68ede01fe8f50e08a4549a15cdf","profile":"annexLocal","kind":"beforeAfter","probes":2}],
  ["test/annexB/language/function-code/switch-dflt-decl-nostrict.js",{"sha256":"a34cb7cf7a97352d96d87eb01d819c5f696054b68d8d2aad39a8761ca04ca885","profile":"annexLocal","kind":"beforeAfter","probes":2}],
  ["test/annexB/language/global-code/script-decl-lex-collision.js",{"sha256":"ed48784b7378374223cd93181925314720bb4418aa90d3337e214fb81db233c8","profile":"annexCollision","kind":"collision","probes":2}],
]);

const metadata = {flags:["noStrict"],modes:["sloppy"]};
const profiles = new Map([["annexLocal",metadata],["annexCollision",metadata]]);
export const {verifyEval, requireSource} = pinned(cases,profiles);

function callable(ctx,path,key,fnProto,base) {
  const f = ctx[key];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,key,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",key,false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),base,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
  return f;
}

function host(ctx,path,fnProto,base,SyntaxErr) {
  const source = "var x; let test262Fn;";
  const api = Object.create(null);
  const name = "test262Fn";
  assert.equal("$262" in ctx,false,path);
  assert.equal(name in ctx,false,path);
  let calls = 0;
  let thrown = 0;
  let published;
  const run = {
    evalScript(text) {
      assert.equal(this,api,path);
      assert.equal(arguments.length,1,path);
      assert.equal(calls++,0,path);
      assert.equal(text,source,path);
      published = callable(ctx,path,name,fnProto,base);
      assert.equal("x" in ctx,false,path);
      const script = new Script(source,{filename:path+"#evalScript"});
      try { script.runInContext(ctx,{timeout:1000}); }
      catch (error) {
        assert.equal(Object.getPrototypeOf(error),SyntaxErr.prototype,path);
        thrown++;
        assert.equal("x" in ctx,false,path);
        throw error;
      }
      assert.fail(path);
    }
  }.evalScript;
  Object.setPrototypeOf(run,null);
  Object.defineProperty(api,"evalScript",{value:Object.freeze(run)});
  Object.defineProperty(ctx,"$262",{value:Object.freeze(api)});
  return () => {
    assert.equal(calls,1,path);
    assert.equal(thrown,1,path);
    assert.equal("x" in ctx,false,path);
    assert.equal(callable(ctx,path,name,fnProto,base),published,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  const fnProto = ctx.Function.prototype, base = ctx.Object.prototype;
  const SyntaxErr = ctx.SyntaxError, ReferenceErr = ctx.ReferenceError;
  for (const key of ["a","x","g","f","err1","err2"]) assert.equal(key in ctx,false,path);
  const failure = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const verify = spec.kind === "collision" ? host(ctx,path,fnProto,base,SyntaxErr) : undefined;
  return result => {
    failure();
    assert.equal(result,undefined,path);
    assert.equal("f" in ctx,false,path);
    switch (spec.kind) {
      case "arguments":
        for (let i=0;i<3;i++) {
          probes.same("[object Arguments]");
          probes.same(undefined);
          probes.same(undefined);
          probes.same("function");
        }
        probes.same("number");
        probes.same("number");
        break;
      case "beforeAfter":
        for (const name of ["err1","err2"]) {
          probes.same(undefined);
          expectData(path,ctx,name,undefined,true,true,false);
        }
        break;
      case "collision":
        probes.throws(SyntaxErr);
        probes.throws(ReferenceErr,"no bindings created");
        verify();
        break;
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

export const annexLocal = makeObserver(select(cases,"annexLocal"),monitor);
export const annexCollision = makeObserver(select(cases,"annexCollision"),monitor);
