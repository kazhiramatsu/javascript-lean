import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.2_A17_T2.js",{"sha256":"92db0491920201fad1b952340047e253eaab3c361d70db75f4b0ca515a88580f","kind":"throw","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A17_T3.js",{"sha256":"935c7a66724126d9493c20c7502194f7b99b8c1fabc532ee2976c46b65df832a","kind":"return","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A18_T1.js",{"sha256":"4c233fda416c3f2770a5c717a9b9e1db02e1b3b98d29289440655203d99ed215","kind":"anonymous","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A18_T2.js",{"sha256":"fe39f8a38a5c4560342e98d31a12e3ee200bbcfa8f4e58d1889aaaa0679c45df","kind":"named","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T1.js",{"sha256":"a3d9d27ff00fd6e0d4504cd99dd0c0d8b97534a250d3bb4d1f18b739fe82b508","kind":"outside","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T2.js",{"sha256":"6dd149d1bfaa9019d8af392da3ef2d7a91fc1f6e4f019ffbf66868139861f626","kind":"inside","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T3.js",{"sha256":"a13912302d92545526b12a42628d31c76b765a843415a58dac5851c2e0baa5f3","kind":"caught","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T4.js",{"sha256":"a38bb0c88ad184b31febc3a12468a356fbc01b5c7a2260e8bb2ab9012ef3440e","kind":"nested","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T5.js",{"sha256":"0eb107ae878a96744462f9fc0dc080f5f016382ec7bd57f557a38cc9854c66ff","kind":"localCatch","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T6.js",{"sha256":"ccc24dfb65fff738dbafc02f9cad706e0638da4d55a304e9cacfce1be55750dc","kind":"replace","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T7.js",{"sha256":"b9be68cb75126512b529318bc316678bf9c27f0ba902ce40e38b736ac6f36064","kind":"in","profile":"ordinaryWithSloppy"}],
  ["test/language/statements/function/S13.2.2_A19_T8.js",{"sha256":"7be4dd985632c0a8c7c7e4ca808b013e58339f7d667e7f9a6a382926b039061a","kind":"twice","profile":"ordinaryWithSloppy"}],
]);


const profiles = new Map([["ordinaryWithSloppy",{flags:["noStrict"],modes:["sloppy"]}]]);
const {verifyEval,requireSource} = pinned(cases,profiles);
export {verifyEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  const root = ctx.Object.prototype, proto = ctx.Function.prototype;
  const text = proto.toString, values = ctx.Array.prototype.values;
  const clean = noFailure(ctx,path), checks = sameChecks(ctx,path,[]);
  const missing = name => assert.equal(name in ctx,false,path);
  const global = (name,value,configurable = false) =>
    expectData(path,ctx,name,value,true,true,configurable);
  const fn = (obj,name,configurable) => {
    const f = obj[name];
    expectData(path,obj,name,f,true,true,configurable);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",0,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  };
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    for (const id of ["arguments","e"]) missing(id);
    const obj = ctx.__obj;
    assert.equal(Object.getPrototypeOf(obj),root,path);
    global("__obj",obj,["return","throw","named"].includes(k));
    if (k === "throw" || k === "return") {
      global("p1","alert",true);
      global("resukt",k === "throw" ? "alert" : "w1");
      expectData(path,obj,"p1","w1",true,true,true);
      assert.notEqual(fn(ctx,"getRight",k === "throw"),fn(obj,"getRight",true),path);
      missing("result");
      return;
    }
    if (k === "named" || k === "anonymous") {
      global("callee",0,k === "named");
      global("b",true);
      expectData(path,obj,"callee","a",true,true,true);
      const args = ctx.result;
      global("result",args,true);
      assert.equal(Object.getPrototypeOf(args),root,path);
      assert.notEqual(obj,args,path);
      expectData(path,args,"callee",1,true,false,true);
      expectData(path,args,"length",1,true,false,true);
      expectData(path,args,"0",obj,true,true,true);
      expectData(path,args,Symbol.iterator,values,true,false,true);
      if (k === "named") fn(ctx,"f",false);
      else missing("f");
      return;
    }
    global("a",1);
    expectData(path,obj,"a",k === "replace" || k === "twice" ? 3 : 2,true,true,true);
    if (k === "nested") {
      expectData(path,obj,"__obj",obj.__obj,true,true,true);
      assert.notEqual(obj,obj.__obj,path);
      expectData(path,obj.__obj,"a",3,true,true,true);
      assert.equal("__func" in obj.__obj,false,path);
    }
    assert.equal("__func" in obj,false,path);
    if (k === "inside") missing("__func");
    else {
      const f = fn(ctx,"__func",false);
      if (k === "in") {
        const key = Reflect.apply(text,f,[]);
        assert.equal(key.includes("("),true,path);
        assert.equal(key in obj,false,path);
      }
    }
    if (k === "twice") {
      global("b","a");
      expectData(path,obj,"b","b",true,true,true);
    }
    if (k === "in" || k === "twice") missing("result");
    else global("result",k === "outside" ? 1 : k === "nested" ? 3 : 2,true);
  };
}
export const ordinaryWithSloppy = makeObserver(select(cases,"ordinaryWithSloppy"),monitor);
