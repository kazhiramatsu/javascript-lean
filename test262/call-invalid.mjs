import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/S11.2.3_A2.js",{"sha256":"81ef8754d332adac7070d71d2824ee1324156e85dbd5991ce9b82251cbe65786","profile":"callInvalid","kind":"call_unbound","probes":2}],
  ["test/language/expressions/call/S11.2.3_A3_T1.js",{"sha256":"f6b0365968c548a49061e1ad3658cdb6718ca292267406226f61331de49c4bba","profile":"callInvalid","kind":"call_bool","probes":2}],
  ["test/language/expressions/call/S11.2.3_A3_T2.js",{"sha256":"b3ca57d31972d17c56b65c48d07838bc0e5583a9b4309564c64cd440bb7bb844","profile":"callInvalid","kind":"call_num","probes":2}],
  ["test/language/expressions/call/S11.2.3_A3_T3.js",{"sha256":"9fd736dae28d6e9a9d8cb7195cbd12634fca0396792732510a43b0e9c1fc3e53","profile":"callInvalid","kind":"call_str","probes":2}],
  ["test/language/expressions/call/S11.2.3_A3_T4.js",{"sha256":"68d61c02c6759faf1ea31ed70bf1070bc36424d92193538470f5639d6a6b0b0e","profile":"callInvalid","kind":"call_undef","probes":2}],
  ["test/language/expressions/call/S11.2.3_A3_T5.js",{"sha256":"b9ac71a0a843896a61f541c4df4b000518103a91c4cff50c2083cb81fc4ebb14","profile":"callInvalid","kind":"call_null","probes":2}],
  ["test/language/expressions/call/S11.2.3_A4_T1.js",{"sha256":"900fb456c87dfd945d8ddc43a533d8389345203ff9a2187432bebb7f0276c68b","profile":"callInvalid","kind":"call_boolean","probes":2}],
  ["test/language/expressions/call/S11.2.3_A4_T2.js",{"sha256":"fcc8a59cdaf1518bb2a1a1d216dc7b1fac9d82f917cfe8fac623ad91774c657d","profile":"callInvalid","kind":"call_number","probes":2}],
  ["test/language/expressions/call/S11.2.3_A4_T3.js",{"sha256":"2a03dfe3d7c15d7a4736a82eb311e6ab2befa7efcdb9b88640917f1e54a0392e","profile":"callInvalid","kind":"call_string","probes":2}],
  ["test/language/expressions/call/S11.2.3_A4_T4.js",{"sha256":"aa61d0f37575f4c37733e175850ba484877321400947a300bab1b3ccc486bb97","profile":"callInvalid","kind":"call_global","probes":1}],
  ["test/language/expressions/call/S11.2.3_A4_T5.js",{"sha256":"d30b31f6e28b0c4bb2f89e645de56fc88fec61c8d5ef05a094a9048e1f9fdc52","profile":"callInvalid","kind":"call_math","probes":1}],
  ["test/language/expressions/new/S11.2.2_A2.js",{"sha256":"20d5d14af8436d2c4957e88da123d11518aa082d36298da1ebd4c651dba6c895","profile":"callInvalid","kind":"new_unbound","probes":2}],
  ["test/language/expressions/new/S11.2.2_A3_T1.js",{"sha256":"8f4a48554047cedb45290f9841650863a015ae3b250de80c6487526d6a148dc0","profile":"callInvalid","kind":"new_bool","probes":3}],
  ["test/language/expressions/new/S11.2.2_A3_T2.js",{"sha256":"330d10aa81e80fce849db134b2cddac64e3fecccaa69a41f3c67639c9f8151c3","profile":"callInvalid","kind":"new_num","probes":3}],
  ["test/language/expressions/new/S11.2.2_A3_T3.js",{"sha256":"a7bd4c8ab26b437a13090c432342c31f6bebbd7e989e01769d30df55147ccd58","profile":"callInvalid","kind":"new_str","probes":3}],
  ["test/language/expressions/new/S11.2.2_A3_T4.js",{"sha256":"992ac4c63d4bd08291ec0d263c7dc7dadd2bfb35af160ef82cc0e5adc60e39e4","profile":"callInvalid","kind":"new_undef","probes":3}],
  ["test/language/expressions/new/S11.2.2_A3_T5.js",{"sha256":"99a3254f6d13d7706928fdd5657c2ecc08ffce291544f493105b1da53b288303","profile":"callInvalid","kind":"new_null","probes":3}],
  ["test/language/expressions/new/S11.2.2_A4_T1.js",{"sha256":"e4eba376ae6da1e032dd80828733fc54254dfa858f095bdacd5022759c0f52fb","profile":"callInvalid","kind":"new_boolean","probes":3}],
  ["test/language/expressions/new/S11.2.2_A4_T2.js",{"sha256":"4c14e66811ca61395a1acabe739378d293e8e38904bd01ac791df2aecf946cec","profile":"callInvalid","kind":"new_number","probes":3}],
  ["test/language/expressions/new/S11.2.2_A4_T3.js",{"sha256":"689924f7a2ab8720a1ebc7282d1d1fc43ec8f6a933a0dba8ffdb2cbd13235b61","profile":"callInvalid","kind":"new_string","probes":3}],
  ["test/language/expressions/new/S11.2.2_A4_T4.js",{"sha256":"e9c15cb4b539aaf491f4d2d1cbdb4a1a3f926476266c0965bbaa02496aa9f4ae","profile":"callInvalid","kind":"new_global","probes":2}],
  ["test/language/expressions/new/S11.2.2_A4_T5.js",{"sha256":"872f04054849e389a65bf3e37bdceb485b658f8db84e8c4aec5cedba9dfc8361","profile":"callInvalid","kind":"new_math","probes":3}],
]);

const profiles = new Map([["callInvalid",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

// Observe instanceof only on a separate authenticated run. Preserve the
// inherited intrinsic and both prototype identities from before the Script.
function inspect(ctx,path,kind,total) {
  const F = ctx.Function.prototype[Symbol.hasInstance];
  const R = ctx.ReferenceError, T = ctx.TypeError;
  const rp = R.prototype, tp = T.prototype;
  const seen = new Set();
  const check = noFailure(ctx,path);
  for (const C of [R,T]) {
    Object.defineProperty(C,Symbol.hasInstance,{
      configurable:true,
      value(e) {
        const reference = kind.endsWith("_unbound");
        assert.equal(this,C,path);
        assert.equal(C,reference ? R : T,path);
        assert.equal(arguments.length,1,path);
        assert.equal(Object.getPrototypeOf(e),reference ? rp : tp,path);
        assert.ok(!seen.has(e),path);
        seen.add(e);
        const ok = Reflect.apply(F,this,[e]);
        assert.equal(ok,true,path);
        return ok;
      },
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen.size,total,path);
    check();
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const k = spec.kind.split("_")[1];
  const R = ctx.ReferenceError, T = ctx.TypeError;
  const wrappers = new Map([
    ["boolean",[ctx.Boolean.prototype,ctx.Boolean.prototype.valueOf,true]],
    ["number",[ctx.Number.prototype,ctx.Number.prototype.valueOf,1]],
    ["string",[ctx.String.prototype,ctx.String.prototype.valueOf,"1"]]
  ]);
  const ordinary = new Map([
    ["bool",true],["num",1],["str","1"],["undef",undefined],["null",null]
  ]);
  const check = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    check();
    assert.equal(ctx.ReferenceError,R,path);
    assert.equal(ctx.TypeError,T,path);
    assert.equal("e" in ctx,false,path);
    if (ordinary.has(k)) {
      expectData(path,ctx,"x",ordinary.get(k),true,true,false);
    } else if (wrappers.has(k)) {
      const [proto,read,want] = wrappers.get(k);
      const x = ctx.x;
      expectData(path,ctx,"x",x,true,true,false);
      assert.equal(Object.getPrototypeOf(x),proto,path);
      assert.equal(Reflect.apply(read,x,[]),want,path);
    } else if (spec.kind==="new_math") {
      expectData(path,ctx,"x",undefined,true,true,false);
    } else {
      assert.ok(["global","unbound","math"].includes(k),path);
      assert.equal("x" in ctx,false,path);
    }
    trace(row,mode,spec,source,t=>inspect(t,path,spec.kind,spec.probes));
  };
}
export const callInvalid = makeObserver(cases,monitor);
