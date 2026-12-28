import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.1_A7_T1.js",{"sha256":"df496e66c937d6f1ef1d387177b1d2e6a38311532781935052c6611ca84b1dc8","kind":"null","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A7_T2.js",{"sha256":"7092bfdb79e40758482417e14ff135f645e1ef8dc271ef243e1adc73b70f480b","kind":"null","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A7_T3.js",{"sha256":"f17a26c2348f46ec9ac86d054b6694ad89771ce898960bf3aa8bd98e1d5cfb85","kind":"implicit","profile":"ordinaryResolutionSloppy"}],
  ["test/language/statements/function/S13.2.1_A7_T4.js",{"sha256":"32a2beaef7f38aaa94b7c730fd5a0d96a93b2d43bea9c0476d9e5cca39f474c4","kind":"scoped","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A8_T1.js",{"sha256":"2c31b73374ad56a6ab7bc1a5d317ffdb21db4ace0321aca3183f071a3032bacb","kind":"throw","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A8_T2.js",{"sha256":"b9ee1015ead8f7d377c93fd941341752e9315c51a32a28d46286a76c2700f1af","kind":"signal","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A9.1_T1.js",{"sha256":"f0f393ad1aece3463076651d5831c4a1b297ad0882f2c3c50792c6c1dccb4073","kind":"fall","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A9.1_T2.js",{"sha256":"6db1e99f8d21630c12524db8dfa419d41ab830e794ed1ea29235ca79b71d2760","kind":"fall","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A9_T1.js",{"sha256":"f22f8e3625fbf2714d3d881470adea4d6981ae6bf0802d77aaa176c3c5e0a509","kind":"bare","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13.2.1_A9_T2.js",{"sha256":"6dcf92455ca1b63e3d3bee92855fa5e452444a64304ec13e44036dd7cc787cd3","kind":"bare","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A1.js",{"sha256":"84a42961b21038a158acc4e296937be83699ee45f0e9a1be96da5b2ea2f790b6","kind":"named","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A10.js",{"sha256":"422b3ca783546e1be72ea606ea66a933ddb9d29f403a864ca697d3372f359827","kind":"method","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A12_T1.js",{"sha256":"ae56447138348ab8cd3ceeb67063d1c429bf605a1d5396c1b52a894860b980e2","kind":"globalDelete","profile":"ordinaryResolutionSloppy"}],
  ["test/language/statements/function/S13_A12_T2.js",{"sha256":"3ead9524a6fc5e839fd94077ce86b3f8f8971f40c0b49b64e418c785db3b0e53","kind":"localDelete","profile":"ordinaryResolutionSloppy"}],
  ["test/language/statements/function/S13_A17_T1.js",{"sha256":"4ec2d8e9244cb975439b2b201f966be9f67f6f176380803268eefa2abaad1ede","kind":"twice","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A17_T2.js",{"sha256":"cdcd6b0b15bd2400a6151200275952d2d3d5ed73c32729bde7696f46b8e390ea","kind":"namedTwice","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A19_T1.js",{"sha256":"e0882c616a757b45f7828730ee83da83c79ef5c9c247201dbb5d0bd95b0ce617","kind":"globalReplace","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A19_T2.js",{"sha256":"1de7a3f426a6b1c2cec2536b5514943b4dc1f4ce25ba4eb70fa5f8f26d15a96d","kind":"localReplace","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A6_T1.js",{"sha256":"46b94097d39bd54e63cb5045b54dd08ea13951a0f91ec091a73b66796f0b7882","kind":"same","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A6_T2.js",{"sha256":"767ba6630825dbf1a8b5965ac1d18a8c34a506197d9f7d2b5ebd02eef8090859","kind":"last","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S13_A7_T1.js",{"sha256":"ab3449861b952c99e671f30f82bf6f6eec8642b588909474bdad43496ef12c67","kind":"dormant","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S14_A3.js",{"sha256":"ab49a5f155d10599db6c62b6e78a915596c38384a918fb1e77996840c7696295","kind":"nested","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S14_A5_T1.js",{"sha256":"f8fc3563d71a81d24382bec998641ec0e4eb60e0f9cec385b9e68188ae45ba64","kind":"mixed","profile":"ordinaryResolution"}],
  ["test/language/statements/function/S14_A5_T2.js",{"sha256":"ebc337ad8c23d0a5c6aaec25f2c7b998890494451ccb47635fa999e37957c985","kind":"unicode","profile":"ordinaryResolution"}],
]);


const profiles = new Map([
  ["ordinaryResolution",{flags:[],modes:["sloppy","strict"]}],
  ["ordinaryResolutionSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const {verifyEval, requireSource, trace} = pinned(cases,profiles);
export {verifyEval};

// Only the independent authenticated replay instruments instanceof.
// Keep the constructor and error prototypes captured before running code.
function inspect(ctx,path,k) {
  const reference = k === "implicit" || k === "scoped";
  const target = reference ? ctx.Test262Error : ctx.TypeError;
  const prototype = reference ? ctx.ReferenceError.prototype : ctx.TypeError.prototype;
  const has = ctx.Function.prototype[Symbol.hasInstance];
  let hits = 0;
  Object.defineProperty(target,Symbol.hasInstance,{
    configurable:true,
    value(e) {
      hits++;
      assert.equal(this,target,path);
      assert.equal(Object.getPrototypeOf(e),prototype,path);
      const observed = Reflect.apply(has,this,[e]);
      assert.equal(observed,!reference,path);
      return observed;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(hits,k === "scoped" ? 2 : 1,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  const root = ctx.Object.prototype, fnProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path), complete = sameChecks(ctx,path,[]);
  const global = (name,x,c = false) => expectData(path,ctx,name,x,true,true,c);
  const missing = name => assert.equal(name in ctx,false,path);
  const fn = (binding = "__func", name = binding, n = 0) => {
    const f = ctx[binding];
    global(binding,f);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  };
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    switch (k) {
      case "null": fn(); global("x",null); break;
      case "implicit": fn(); global("x",1,true); global("__x",1); break;
      case "scoped": fn(); missing("x"); global("__x",true); break;
      case "throw": fn(); global("x",undefined); break;
      case "signal":
        fn("__func","__func",1);
        global("CATCH_ME_IF_YOU_CAN",true);
        global("x",undefined);
        break;
      case "fall": fn(); global("x",true); break;
      case "bare": fn(); global("x",1); break;
      case "named":
        fn("__func","__exp__func");
        missing("__exp__func");
        break;
      case "method":
        assert.equal(Object.getPrototypeOf(ctx.__music_box),root,path);
        expectData(path,ctx.__music_box,"ziggy",fn("__ziggy__func"),true,true,true);
        break;
      case "globalDelete":
      case "localDelete":
        global("ALIVE","Letov is alive",true);
        if (k === "globalDelete") fn();
        else { fn("__cont"); missing("__func"); }
        break;
      case "twice":
      case "namedTwice":
        fn(); global("__result","TWO"); break;
      case "globalReplace": global("__decl",1); break;
      case "localReplace": missing("__decl"); break;
      case "same":
        global("__store__func",fn());
        global("__1","A");
        global("__A","A");
        break;
      case "last":
        fn();
        global("__result","SECOND");
        break;
      case "dormant":
        fn();
        for (let i = 2; i <= 6; i++) fn("__func__" + i);
        for (const name of ["b","c","inc","d","B"]) missing(name);
        break;
      case "nested": fn(); missing("__gunc"); break;
      case "unicode":
      case "mixed":
        fn(); break;
      default: assert.fail(path);
    }
    if (["implicit","scoped","twice","namedTwice"].includes(k)) {
      trace(row,mode,spec,source,realm => inspect(realm,path,k));
    }
  };
}
export const ordinaryResolution = makeObserver(select(cases,"ordinaryResolution"),monitor);
export const ordinaryResolutionSloppy = makeObserver(select(cases,"ordinaryResolutionSloppy"),monitor);
