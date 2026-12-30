// The fixed source and both harness files must match before enabling
// direct eval. Observe the RegExp arguments without replacing eval.
import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/RegExp/S15.10.4.1_A5_T3.js",{
    profile:"regExpEvalInvalid",dynamic:true,flags:"migr",
    sha256:"27aa5356ec57605be4c1aca45a089f83f9527dfc9f3a01fbe59df684dc7b369e",
  }],
  ["test/built-ins/RegExp/S15.10.4.1_A8_T11.js",{
    profile:"regExpEvalMath",dynamic:true,flags:"g",
    sha256:"c58da73ed4e9a237b19ddf8e0de9cf462e2128ad83fed642317bda14d5502d71",
  }],
]);
const profiles = new Map([...cases.values()].map(({profile})=>[profile,{flags:[],modes:["sloppy","strict"]}]));
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export const regExpEvalFlags = p => profiles.has(p);

export function evalFlagPlan(row,profile,source,harness) {
  const {path} = row, spec = cases.get(path);
  assert.deepEqual(row.features,[],path);
  assert.equal(verifyEval(row,profile,harness),true,path);
  requireSource(row,spec,source);
  return (ctx,mode)=>{
    const intrinsic = ctx.eval;
    return ()=>{
      assert.equal(ctx.eval,intrinsic,path);
      trace(row,mode,spec,source,other=>observe(other,spec,path));
    };
  };
}

function observe(ctx,spec,path) {
  const intrinsic = ctx.eval, invalid = spec.profile === "regExpEvalInvalid";
  const {RegExp:RE,SyntaxError:E,Math:M} = ctx;
  let calls = 0, same = 0, different = 0, value, error;
  ctx.RegExp = new Proxy(RE,{construct(fn,args,target) {
    assert.equal(++calls,1,path);
    assert.equal(target,ctx.RegExp,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],invalid ? "" : M,path);
    assert.equal(args[1],spec.flags,path);
    try {
      value = Reflect.construct(fn,args,target);
      return value;
    } catch (e) {
      error = e;
      throw e;
    }
  }});
  for (const key of ["sameValue","notSameValue"])
    ctx.assert[key] = new Proxy(ctx.assert[key],{apply(fn,self,args) {
      assert.equal(calls,1,path);
      if (key === "sameValue") ++same;
      else ++different;
      return Reflect.apply(fn,self,args);
    }});
  return ()=>{
    assert.equal(ctx.eval,intrinsic,path);
    assert.deepEqual([calls,same,different],invalid ? [1,1,0] : [1,4,1],path);
    if (invalid) {
      assert.equal(value,undefined,path);
      assert.equal(Object.getPrototypeOf(error),E.prototype,path);
      assert.equal(error.constructor,E,path);
    } else {
      assert.equal(error,undefined,path);
      assert.equal(ctx.__re,value,path);
      assert.equal(Object.getPrototypeOf(value),RE.prototype,path);
      assert.equal(value.source,"[object Math]",path);
      assert.equal(value.flags,"g",path);
      assert.equal(value.lastIndex,0,path);
    }
  };
}
