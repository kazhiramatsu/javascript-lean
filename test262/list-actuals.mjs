import assert from "node:assert/strict";
import { Script } from "node:vm";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/types/list/S8.8_A2_T1.js",{"sha256":"e1225f82a65ceeb0c84efb34deb8acdc56258d19cee8d115dcb9f0f593e2e596","profile":"listActuals","kind":"many","probes":0}],
  ["test/language/types/list/S8.8_A2_T2.js",{"sha256":"cb05cc200a4f0f3b6e4d58c83145a6c92ff883fecd9e6466e00c8e69838c4f42","profile":"listActuals","kind":"sparse","probes":0}],
  ["test/language/types/list/S8.8_A2_T3.js",{"sha256":"00292fcadcad74420790e9b83f147f6a568b814ce71dbe79b09218feb66d4ed3","profile":"listActuals","kind":"concat","probes":0}],
]);

const profiles = new Map([["listActuals",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const samples = new Map([
  ["many",["__mFunc(1,2,3)",3]],
  ["sparse",["__mFunc([,,])",1]],
  ["concat",["__mFunc('A','B','C','D','E','F')","ABCDEF"]],
]);

function inspect(ctx,path) {
  const proto = ctx.Function.prototype;
  const names = ["__mFunc","__accum","i"];
  bindings(ctx,path,names,new Map());
  const finish = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    finish();
    const fn = ctx.__mFunc;
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),proto,path);
    assert.equal(fn.name,"__mFunc",path);
    assert.equal(fn.length,0,path);
    bindings(ctx,path,names,new Map([["__mFunc",fn]]));
  };
}

export const listActuals = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const { path } = row;
  const inspectPrimary = inspect(ctx,path);
  return result => {
    inspectPrimary(result);
    // Reapply only the fresh realm's function. These extra invocations
    // check arity and argument order without adding observations.
    trace(row,mode,spec,source,t => {
      const inspectSecond = inspect(t,path);
      return output => {
        inspectSecond(output);
        const probes = [samples.get(spec.kind), ...(spec.kind === "concat"
          ? [["__mFunc('CA','B')","CAB"],["__mFunc()",""]]
          : [["__mFunc([,,,],2,[],4)",4],["__mFunc()",0]])];
        for (const [call,expected] of probes)
          assert.equal(new Script(call).runInContext(t,{timeout:1000}),expected,path);
        assert.equal("i" in t,false,path);
        assert.equal("__accum" in t,false,path);
      };
    });
  };
});
