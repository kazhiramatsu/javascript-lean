import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13_A2_T1.js",{"sha256":"52e55c9c4c0a9f469d52eec16b89ad4218e67bf2a9dfa40c9cff4e3f80577410","kind":"identity","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A2_T2.js",{"sha256":"c26bc20fa2786f14fdd7b5fc5ddeda75cb34749fad0bc0096ea6595cee607466","kind":"coerce","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A2_T3.js",{"sha256":"5640f5dd8671b450446f1033c220d0c4d2ad97ccfe164a039a4250e2cceeb351","kind":"join","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A3_T1.js",{"sha256":"ffb01f625dcd0e67519cb4af528302c087f56fe481a5db2f2b984b566e339c0c","kind":"private","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A3_T2.js",{"sha256":"dc39abf77bdcce8628b3abdcba9aa506a87d16bf76a0e2bc29dfffadf3e17e32","kind":"outer","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A3_T3.js",{"sha256":"7bb193c5b176bb466c67615b3021339e6f51dc3a65c2248f911033dead0a49dd","kind":"declaration","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A4_T1.js",{"sha256":"42f7254d88a2443244d15697bb0fac1e4dd8e1c14cc3fbd5d13253137c247a95","kind":"literal","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A4_T2.js",{"sha256":"9e3f6fd20001d2d183d42b5a8fc37947c3712fa395031b755f1d80d931281fc2","kind":"increment","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A4_T3.js",{"sha256":"5e747ebca11901b1e69e5c112b0d89bbbb7895cc398c579b3e88a1e5301d6684","kind":"nested","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A4_T4.js",{"sha256":"840a9a40e00b9e8fc4284de1c13e0a72723b6dd6ea564224a1940d8e7b926b87","kind":"fields","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S13_A9.js",{"sha256":"840f1ba1a1ed927ab43b010f8fedf8d20f2877b8a5e60cc4e4d6681bbc1c61b1","kind":"callback","profile":"ordinaryCompute"}],
  ["test/language/statements/function/S14_A2.js",{"sha256":"11e70b55a6948688ed9b95eec8311584a117d22b0147c9204763a73149d60fab","kind":"inline","profile":"ordinaryCompute"}],
]);


const profiles = new Map([["ordinaryCompute",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource} = pinned(cases,profiles);
export {verifyEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  const root = ctx.Object.prototype, proto = ctx.Function.prototype;
  const clean = noFailure(ctx,path), checks = sameChecks(ctx,path,[]);
  const missing = name => assert.equal(name in ctx,false,path);
  const global = (name,value) => expectData(path,ctx,name,value,true,true,false);
  const fn = (binding,n,name = binding) => {
    const f = ctx[binding];
    global(binding,f);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  };
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    for (const id of ["arg","arg1","arg2","arg3","arguments","incrementator","mult","__exp__func","f"]) {
      missing(id);
    }
    switch (k) {
      case "identity": global("x",1); missing("__func"); break;
      case "coerce": global("x","11"); missing("__func"); break;
      case "join": global("x","Obi-Wan"); missing("__func"); break;
      case "private":
      case "outer":
      case "declaration":
        fn("__func",1,k === "private" ? "__exp__func" : "__func");
        global("fact_of_3",6);
        break;
      case "literal": fn("__func",0); break;
      case "increment": fn("__func",1); break;
      case "nested": fn("__func",3); break;
      case "fields":
        assert.notEqual(fn("__func",0),fn("func__",1),path); break;
      case "callback":
        assert.notEqual(fn("__func__INC",1),fn("__func__MULT",3),path); break;
      case "inline":
        missing("fact_of_3"); missing("__func"); break;
      default: assert.fail(path);
    }
  };
}
export const ordinaryCompute = makeObserver(select(cases,"ordinaryCompute"),monitor);
