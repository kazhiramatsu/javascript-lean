import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { nestedScripts } from "./global-script-host.mjs";

const cases = new Map([
  ["test/language/global-code/decl-func-dup.js",{"sha256":"b8fa69a538477c0a1ddf5d13004da0a18bb79ed6c723460404d0b71921b3d962","kind":"inline","probes":1,"profile":"globalSelected"}],
  ["test/language/global-code/script-decl-func-dups.js",{"sha256":"162e4bfb833c09827a3deddb4a88d84a0b37a6dd36174e52b8afa5a7043c56f2","kind":"joined","probes":1,"profile":"globalSelected"}],
  ["test/language/global-code/script-decl-lex-var-declared-via-eval.js",{"sha256":"ce9644b3e5a41836f50e358710331e62782ddab5d3f29481d79acfa00393352c","kind":"eval","probes":2,"profile":"globalSelectedEval","dynamic":true}],
]);

const metadata = { flags:[], modes:["sloppy","strict"] };
const profiles = new Map([["globalSelected",metadata],["globalSelectedEval",metadata]]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  const { path } = row;
  requireSource(row,spec,source);
  const strict = mode === "strict";
  const evaluator = ctx.eval;
  const fnProto = ctx.Function.prototype, objProto = ctx.Object.prototype;
  const failure = noFailure(ctx,path);
  const missing = key => assert.equal(key in ctx,false,path);
  function data(key,value,configurable) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,key),
      { value,writable:true,enumerable:true,configurable },path);
  }
  function routine(key,configurable) {
    const f = ctx[key];
    data(key,f,configurable);
    assert.equal(typeof f,"function",path);
    assert.equal(f.name,key,path);
    assert.equal(f.length,0,path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    assert.equal(Object.getPrototypeOf(f.prototype),objProto,path);
    assert.equal(f.prototype.constructor,f,path);
    return f;
  }
  for (const key of ["test262Var","test262Fn","f"]) missing(key);
  if (spec.kind !== "eval") {
    const nested = spec.kind === "joined";
    const value = nested ? 3 : 2;
    const compare = sameChecks(ctx,path,[[value,value]]);
    let original;
    const scripts = nestedScripts(ctx,path,nested ? [{
      text:"function f() { return 1; }function f() { return 2; }function f() { return 3; }",
      before() { missing("f"); },
      after() { original = routine("f",false); }
    }] : []);
    return result => {
      failure();
      compare();
      scripts();
      assert.equal(result,undefined,path);
      const f = routine("f",false);
      if (nested) assert.equal(f,original,path);
      missing("test262Var");
      missing("test262Fn");
    };
  }
  // Preserve direct-eval identity. Observe its two binding effects immediately
  // before each fresh Script, then confirm the new lexical bindings hide them.
  const compare = sameChecks(ctx,path,[[1,1],[2,2]]);
  let original;
  function state() {
    assert.equal(ctx.eval,evaluator,path);
    if (strict) {
      missing("test262Var");
      missing("test262Fn");
    } else {
      data("test262Var",undefined,true);
      const f = routine("test262Fn",true);
      if (original) assert.equal(f,original,path);
      original = f;
    }
  }
  const scripts = nestedScripts(ctx,path,[
    { text:"let test262Var = 1;",before:state,after:state },
    { text:"const test262Fn = 2;",before:state,after:state }
  ]);
  return result => {
    scripts();
    failure();
    compare();
    state();
    missing("f");
    assert.equal(result,undefined,path);
    const names = new Script("[test262Var,test262Fn]").runInContext(ctx,{timeout:1000});
    assert.deepEqual([...names],[1,2],path);
  };
}

export const globalSelected = makeObserver(select(cases,"globalSelected"),monitor);
export const globalSelectedEval = makeObserver(select(cases,"globalSelectedEval"),monitor);
