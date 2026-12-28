import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/call/eval-strictness-inherit-non-strict.js",{"sha256":"63b5239cd80d095dcf86b080b1db5db3f02d81a9e74a3a8fa44419e5904218ae","profile":"evalInheritedSloppy","kind":"increments","probes":3,"dynamic":true}],
  ["test/language/expressions/call/eval-strictness-inherit-strict.js",{"sha256":"3e1871cc9932837097d14d3e8e0e0c9faad89e096587c6138dbce3a4dc5d7f93","profile":"evalInheritedStrict","kind":"errors","probes":3,"dynamic":true}],
]);

const profiles = new Map([
  ["evalInheritedStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["evalInheritedSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const check = noFailure(ctx,path);
  const observe = literalProbes(ctx,path);
  const localEval = ctx.eval;
  const syntax = ctx.SyntaxError;
  const reference = ctx.ReferenceError;
  const errors = [];
  const names = ["count","static","unresolvable"];
  for (const k of names) assert.equal(k in ctx,false,path);
  assert.equal(permitsEval(row,spec.profile),true,path);
  if (mode === "strict") {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        args[1] = new Proxy(args[1],{
          apply(callback,receiver,inputs) {
            try { return Reflect.apply(callback,receiver,inputs); }
            catch (e) { errors.push(e); throw e; }
          }
        });
        return Reflect.apply(fn,self,args);
      }
    });
  }
  return result => {
    check();
    assert.equal(result,undefined,path);
    expectData(path,ctx,"eval",localEval,true,false,true);
    if (mode === "strict") {
      assert.equal(spec.kind,"errors",path);
      observe.throws(syntax);
      observe.throws(syntax);
      observe.throws(reference);
      assert.equal(errors.length,3,path);
      assert.equal(new Set(errors).size,3,path);
      for (const k of names) assert.equal(k in ctx,false,path);
    } else {
      assert.equal(spec.kind,"increments",path);
      observe.same(1);
      observe.same(2);
      observe.same(3);
      expectData(path,ctx,"count",3,true,true,false);
      expectData(path,ctx,"static",undefined,true,true,true);
      expectData(path,ctx,"unresolvable",null,true,true,true);
    }
    observe.finish(spec.probes);
  };
}
export const evalInheritedStrict = makeObserver(select(cases,"evalInheritedStrict"),monitor);
export const evalInheritedSloppy = makeObserver(select(cases,"evalInheritedSloppy"),monitor);
