import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/comments/mongolian-vowel-separator-single-eval.js",{"sha256":"ebf52648c9fc76e9992dd2d8f7581e40c89803a42309add33fc49676a08ce7ef","kind":"comment","probes":1,"profile":"lineEval","dynamic":true}],
  ["test/language/line-terminators/S7.3_A7_T1.js",{"sha256":"b167e636eaecba5a5983499e94c364d8b33389a3933f29a6747e54b0c8d078a9","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":2,"z":3,"v":5}],
  ["test/language/line-terminators/S7.3_A7_T2.js",{"sha256":"2b003345ddc348d45a199bd71e812950e7352ea2f21402e7465bb0f297103d3f","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":3,"z":2,"v":1}],
  ["test/language/line-terminators/S7.3_A7_T3.js",{"sha256":"10a968294c665df76278d3887f43b73ce32fe7feabcb0a7ce146540347be11c3","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":3,"z":2,"v":6}],
  ["test/language/line-terminators/S7.3_A7_T4.js",{"sha256":"7fcb42dfef9fd47306396fa41a331b86e22d75c48b83744cf4711d89a81e5173","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":12,"z":2,"v":6}],
  ["test/language/line-terminators/S7.3_A7_T5.js",{"sha256":"314ed963ae148aed4a68405487270c21c5da3156f6f071a1b82bea81f80c6598","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":16,"z":10,"v":6}],
  ["test/language/line-terminators/S7.3_A7_T6.js",{"sha256":"208af09a6cb341c652cf29e322037d697ee52b98a5e26f3a3e36d371a1430a6a","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":16,"z":3,"v":2}],
  ["test/language/line-terminators/S7.3_A7_T7.js",{"sha256":"79b2bd240573054ec1729a8ab8f8c93a6a96b2610be76df211216d7f070024e4","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":2,"z":3,"v":16}],
  ["test/language/line-terminators/S7.3_A7_T8.js",{"sha256":"fe64d66db9132ffe240d3ea1f8281d01d07cc1f9d5abd212fc82a3127a0f6128","kind":"arithmetic","probes":4,"profile":"lineEval","dynamic":true,"y":2,"z":3,"v":true}],
]);

const profiles = new Map([
  ["lineEval",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource, trace } = pinned(cases,profiles);

const names = ["x","y","z","result"];

// This second realm leaves eval unchanged so the invocation stays direct.
// Instrument the ordinary global slots here only, after authentication.
function writes(ctx,path,mode,spec) {
  const { y,z,v } = spec;
  const evalFn = ctx.eval;
  const noError = noFailure(ctx,path);
  const actual = [];
  for (const name of names) {
    assert.equal(name in ctx,false,path);
    let current;
    Object.defineProperty(ctx,name,{
      configurable:true,enumerable:true,
      get() { return current; },
      set(value) { actual.push([name,value]); current = value; },
    });
  }
  const inputs = [["y",y],["z",z]];
  const direct = [...inputs,["x",v],["x",0]];
  const dynamic = [...inputs,...(mode==="strict" ? [] : [["x",v]]),["result",v]];
  return result => {
    noError();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,evalFn,path);
    assert.deepEqual(actual,[...direct,...direct,...dynamic,["result",0],...dynamic],path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const { path } = row;
  const before = new Set(Reflect.ownKeys(ctx));
  const evalFn = ctx.eval;
  const arithmetic = spec.kind==="arithmetic";
  for (const name of names) assert.equal(name in ctx,false,path);
  const compare = sameChecks(ctx,path,arithmetic ? [] : [[0,0]]);
  const noError = noFailure(ctx,path);
  return result => {
    compare();
    noError();
    assert.equal(ctx.eval,evalFn,path);
    assert.equal(result,undefined,path);
    const expected = new Map();
    if (arithmetic) {
      expected.set("y",spec.y);
      expected.set("z",spec.z);
      expected.set("result",spec.v);
      expected.set("x",mode==="strict" ? 0 : spec.v);
    }
    assert.equal(spec.probes,arithmetic ? 4 : 1,path);
    const additions = Reflect.ownKeys(ctx).filter(k=>!before.has(k));
    assert.deepEqual(additions.sort(),[...expected.keys()].sort(),path);
    bindings(ctx,path,names,expected);
    if (arithmetic) trace(row,mode,spec,source,other=>writes(other,path,mode,spec));
  };
}
export const lineEval = makeObserver(cases,monitor);
