import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/conditional/S11.12_A1.js",{"sha256":"39f1061c03578012e0acb3c5aed3886a83cc5c3bdd2ebddcd020bceaaa4f328e","kind":"eval","profile":"branchSyntaxEval","dynamic":true}],
  ["test/language/expressions/conditional/in-branch-1.js",{"sha256":"70df4114a4fe0f51411fb5be2402f8dbfe5105cdda883fe6c2c496976ef779c5","kind":"in","profile":"branchSyntax","dynamic":false}],
]);


const profiles = new Map(["branchSyntax","branchSyntaxEval"].map(name =>
  [name,{flags:[],modes:["sloppy","strict"]}]));
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const clean = noFailure(ctx,path);
  const names = ["cond1Count","cond2Count","cond1","cond2"];
  for (const x of names) assert.equal(x in ctx,false,path);
  const originalEval = ctx.eval;
  const fnProto = ctx.Function.prototype;
  const dynamic = spec.kind === "eval";
  const compared = sameChecks(ctx,path,dynamic ? [] : [[1,1],[0,0]]);
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(ctx.eval,originalEval,path);
    compared();
    clean();
    if (!dynamic) {
      assert.notEqual(ctx.cond1,ctx.cond2,path);
      for (const x of ["cond1","cond2"]) {
        assert.equal(Object.getPrototypeOf(ctx[x]),fnProto,path);
        assert.equal(ctx[x].name,x,path);
        assert.equal(ctx[x].length,0,path);
      }
      bindings(ctx,path,names,new Map([["cond1Count",1],["cond2Count",0],
        ["cond1",ctx.cond1],["cond2",ctx.cond2]]));
      return;
    }
    bindings(ctx,path,names,new Map());
    // Return the original intrinsic, preserving the identifier reference
    // and the direct-call check. Wrapping eval itself would be indirect.
    trace(row,mode,spec,source,other => {
      const builtin = other.eval;
      let calls = 0;
      Object.defineProperty(other,"eval",{configurable:true,get() {
        calls++;
        return builtin;
      }});
      return result => {
        assert.equal(result,undefined,path);
        assert.equal(calls,10,path);
      };
    });
  };
}

export const branchSyntax = makeObserver(select(cases,"branchSyntax"),monitor);
export const branchSyntaxEval = makeObserver(select(cases,"branchSyntaxEval"),monitor);
