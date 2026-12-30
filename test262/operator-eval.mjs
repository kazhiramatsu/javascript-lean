import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/concatenation/S9.8_A1_T2.js",{"sha256":"6234cffa5d835290033eb2609f7864d34c11c9bf590274dbbd0ebdab19e59b5a","kind":"append","probes":3,"profile":"operatorEval","dynamic":true}],
  ["test/language/expressions/logical-not/S9.2_A1_T2.js",{"sha256":"4ed7414168efd10ae4a428475663476a692036dc1b020e87de368d96cd3f12f0","kind":"logical","probes":3,"profile":"operatorEval","dynamic":true}],
  ["test/language/expressions/unary-plus/S9.3_A1_T2.js",{"sha256":"3fed68a7157dfdd21053a9ec2d6049224bade936790e47a1df470cf53243e425","kind":"plus","probes":3,"profile":"operatorEval","dynamic":true}],
]);

const profiles = new Map([["operatorEval",{flags:[],modes:["sloppy","strict"]}]]);
const controls = pinned(cases,profiles);
export const { permitsEval, verifyEval, requireSource } = controls;

function checkBinding(ctx,mode,path) {
  if (mode === "sloppy") expectData(path,ctx,"x",undefined,true,true,true);
  else assert.equal("x" in ctx,false,path);
}

function observeReads(row,mode,spec,source) {
  const {path} = row;
  const undo = [];
  try {
    controls.trace(row,mode,spec,source,ctx=>{
      const calls = [];
      const mark = (name,wrap) => {
        const descriptor = Object.getOwnPropertyDescriptor(ctx,name);
        const original = descriptor.value;
        expectData(path,ctx,name,original,true,false,true);
        const retained = wrap(original);
        Object.defineProperty(ctx,name,{configurable:true,get(){
          calls.push(name);
          return retained;
        }});
        undo.push(()=>Object.defineProperty(ctx,name,descriptor));
      };
      assert.equal("x" in ctx,false,path);
      mark("eval",fn=>fn);
      mark("isNaN",original=>new Proxy(original,{
        apply(fn,self,args) {
          assert.equal(args.length,1,path);
          assert.ok(Number.isNaN(args[0]),path);
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,true,path);
          calls.push("NaN");
          return result;
        }
      }));
      return result=>{
        assert.equal(result,undefined,path);
        checkBinding(ctx,mode,path);
        assert.deepEqual(calls,spec.kind === "plus"
          ? ["isNaN","NaN","isNaN","NaN","isNaN","eval","NaN"]
          : ["eval"],path);
      };
    });
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),path);
  assert.equal("x" in ctx,false,path);
  const direct = ctx.eval;
  const test = ctx.isNaN;
  const clean = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    clean();
    assert.equal(ctx.eval,direct,path);
    assert.equal(ctx.isNaN,test,path);
    checkBinding(ctx,mode,path);
    observeReads(row,mode,spec,source);
  };
}

export const operatorEval = makeObserver(cases,monitor);
