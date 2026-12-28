import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/block-scope/leave/outermost-binding-updated-in-catch-block-nested-block-let-declaration-unseen-outside-of-block.js",{"sha256":"e032d1e4fccf1d1466d12c4933edeee7c47dfa5e0a5c40628dbdabf2c82bef41","kind":"unresolved","profile":"blockMissing","dynamic":true}],
]);


const profiles = new Map([["blockMissing",{flags:[],modes:["sloppy","strict"]}]]);
const gate = pinned(cases,profiles);
export const {permitsEval,verifyEval} = gate;

function inspect(ctx,path,diagnostic) {
  const clean = noFailure(ctx,path);
  for (const name of ["caught","xx","e","e2"]) assert.equal(name in ctx,false,path);
  let step = 0;
  let evaluated = 0;
  if (diagnostic) {
    ctx.eval = new Proxy(ctx.eval,{
      apply(fn,receiver,args) {
        evaluated++;
        return Reflect.apply(fn,receiver,args);
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(step++,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],25,path);
      assert.equal(args[1],25,path);
      assert.equal(ctx.caught,true,path);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,receiver,args) {
      assert.ok(step === 1 || step === 2,path);
      step++;
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
      assert.equal(ctx.caught,true,path);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(out,undefined,path);
      return out;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(step,3,path);
    assert.equal(evaluated,0,path);
    clean();
    expectData(path,ctx,"caught",true,true,true,false);
    for (const name of ["xx","e","e2"]) assert.equal(name in ctx,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  const done = inspect(ctx,row.path,false);
  return result => {
    done(result);
    gate.trace(row,mode,spec,source,other => inspect(other,row.path,true));
  };
}

export const blockMissing = makeObserver(cases,monitor);
