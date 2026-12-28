import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData, ordinary } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/var-env-func-init-local-new-delete.js",{"sha256":"7323dcde9dbd0e76927a8d14256d154fd566aceb39681475e8f8255e01c61112","kind":"deleteFn","profile":"evalCellsSloppy","dynamic":true}],
  ["test/language/eval-code/direct/var-env-func-init-local-new.js",{"sha256":"467a0ed253dc12068b2d116ff3a63ea459a27b8d272c25ba1be36fb8a6a52543","kind":"mutateFn","profile":"evalCellsSloppy","dynamic":true}],
  ["test/language/eval-code/direct/var-env-func-init-local-update.js",{"sha256":"6a67b5d23f4a63997c90d2cac550a8413cf303dfa27759027fcc32a38e0d628a","kind":"replaceFn","profile":"evalCellsSloppy","dynamic":true}],
  ["test/language/eval-code/direct/var-env-var-init-local-exstng.js",{"sha256":"755358d24f41151be3c082c9a69bc76961aaa6938bf843821222add0b10ba9d5","kind":"reuseVar","profile":"evalCellsSloppy","dynamic":true}],
  ["test/language/eval-code/direct/var-env-var-init-local-new-delete.js",{"sha256":"3b93c4b28506a169ee9bdc9c99ae6a0e0f1a398a737ff7bd8c9a3616cb60e11f","kind":"deleteVar","profile":"evalCellsSloppy","dynamic":true}],
  ["test/language/eval-code/direct/var-env-var-init-local-new.js",{"sha256":"c4a15286fe014009bd45f58dce2d29b9bad1ca7f38f6f300a2548d7a0639064d","kind":"mutateVar","profile":"evalCellsSloppy","dynamic":true}],
]);


const { verifyEval, requireSource } = pinned(cases,new Map([
  ["evalCellsSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]));
export { verifyEval };

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, {kind} = spec;
  const evaluator = ctx.eval;
  const Expected = ctx.ReferenceError, proto = Expected.prototype;
  const fnProto = ctx.Function.prototype, objProto = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const removed = kind === "deleteFn" || kind === "deleteVar";
  const mutable = kind === "mutateFn" || kind === "mutateVar";
  const func = kind.endsWith("Fn");
  const update = func ? 5 : 4;
  const old = kind === "reuseVar" ? 44443 : undefined;
  const values = func ? [["function","function"],[33,33]] : [[old,old]];
  if (mutable) values.push([update,update,"binding is mutable"]);
  const done = sameChecks(ctx,path,values);
  const keys = ["f","x","initial","postDeletion","postAssignment"];
  for (const key of keys) assert.equal(key in ctx,false,path);
  let called = 0, failed = 0, count = 0;
  function snapshot() {
    for (const key of ["f","x"]) assert.equal(key in ctx,false,path);
    if (func) ordinary(path,ctx.initial,fnProto,objProto);
    expectData(path,ctx,"initial",func ? ctx.initial : old,true,true,false);
    if (mutable) expectData(path,ctx,"postAssignment",update,true,true,false);
    else assert.equal("postAssignment" in ctx,false,path);
    if (!removed) assert.equal("postDeletion" in ctx,false,path);
    else {
      expectData(path,ctx,"postDeletion",ctx.postDeletion,true,true,false);
      assert.equal(typeof ctx.postDeletion,"function",path);
      assert.equal(Object.getPrototypeOf(ctx.postDeletion),fnProto,path);
      expectData(path,ctx.postDeletion,"name","postDeletion",false,false,true);
      expectData(path,ctx.postDeletion,"length",0,false,false,true);
      assert.notEqual(ctx.initial,ctx.postDeletion,path);
    }
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(count++,0,path);
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,kind === "deleteFn" ? 3 : 2,path);
    assert.equal(args[0],Expected,path);
    assert.equal(typeof args[1],"function",path);
    if (removed) assert.equal(args[1],ctx.postDeletion,path);
    if (kind === "deleteFn") assert.equal(args[2],"binding may be deleted",path);
    done();
    snapshot();
    const forwarded = [...args];
    forwarded[1] = new Proxy(args[1],{apply(callback,receiver,actual) {
      assert.equal(called++,0,path);
      assert.equal(actual.length,0,path);
      try { return Reflect.apply(callback,receiver,actual); }
      catch (error) {
        assert.equal(Object.getPrototypeOf(error),proto,path);
        assert.equal(error.constructor,Expected,path);
        failed++;
        throw error;
      }
    }});
    const result = Reflect.apply(fn,self,forwarded);
    assert.equal(result,undefined,path);
    return result;
  }});
  return result => {
    done();
    clean();
    snapshot();
    assert.equal(result,undefined,path);
    assert.equal(called,1,path);
    assert.equal(failed,1,path);
    assert.equal(count,1,path);
    assert.equal(ctx.eval,evaluator,path);
  };
}
export const evalCellsSloppy = makeObserver(select(cases,"evalCellsSloppy"),monitor);
