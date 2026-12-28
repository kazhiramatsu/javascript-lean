import assert from "node:assert/strict";
import { Script } from "node:vm";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/eval-optional-call.js",{"sha256":"8ee86992e92b85c7155b8adf6c84d6923099693407792ca0100c81d8cc626f39","kind":"eval","profile":"chainEval","dynamic":true}],
]);


const profiles = new Map([["chainEval",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,permitsEval,requireSource,trace} = pinned(cases,profiles);
export { verifyEval, permitsEval };
const snapshot = new Script("[a,b]");

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const builtin = ctx.eval;
  const proto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const verified = sameChecks(ctx,path,[
    ["global","global",'fn() returns "global" value from indirect eval'],
    ["global","global",'b is "global", from indirect eval not observing parameter']
  ]);
  const names = ["a","b","fn"];
  for (const name of names) assert.equal(name in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    verified();
    clean();
    assert.equal(ctx.eval,builtin,path);
    bindings(ctx,path,names,new Map([["fn",ctx.fn]]));
    assert.equal(Object.getPrototypeOf(ctx.fn),proto,path);
    expectData(path,ctx.fn,"length",0,false,false,true);
    expectData(path,ctx.fn,"name","fn",false,false,true);
    const values = snapshot.runInContext(ctx,{timeout:1000});
    assert.equal(values[0],"global",path);
    assert.equal(values[1],"global",path);
    trace(row,mode,spec,source,other => {
      // Preserve the intrinsic identity. A proxy around eval would
      // change any direct source call into an indirect one.
      const original = other.eval;
      let reads = 0;
      Object.defineProperty(other,"eval",{configurable:true,get() {
        reads++;
        return original;
      }});
      return output => {
        assert.equal(output,undefined,path);
        assert.equal(reads,2,path);
      };
    });
  };
}

export const chainEval = makeObserver(cases,monitor);
