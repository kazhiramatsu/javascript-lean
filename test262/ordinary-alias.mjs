import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S10.1.1_A1_T1.js",{"sha256":"f9555e85129ba847c370f74646ee81817ceb56c010a26486d0aef9620ef4cc0f","kind":"named","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A1_T1.js",{"sha256":"92538a981853d536d0a90d3db608f7a8f0ff8a0b526a6b354504076d49c3b447","kind":"chain","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A4_T1.js",{"sha256":"70714d94b791ae02d35517762f6bd4fa0e28a703f3923ccb9507b332d835e71f","kind":"number","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A4_T2.js",{"sha256":"36a3a34e25761f76952ef20328f025b8330daabf22d253dcd07d750deb126b61","kind":"text","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A4_T3.js",{"sha256":"5eaa5ee36d2438b3e0db61641e0f0c09e93753ad78f1bfc27cea76a14bf4e495","kind":"pi","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A4_T4.js",{"sha256":"1ddc5f7a61edc526a27756db0f46a488c0016c0ced6aa836884250afae911b75","kind":"e","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A6_T1.js",{"sha256":"95976f819820eb2a5f0ab9f86f915b153ed9a07e5ae00b072a0dc4d685aa08e7","kind":"loose","profile":"ordinaryAliasSloppy"}],
  ["test/language/statements/function/S13.2.1_A6_T2.js",{"sha256":"8e3e07a80eefa5a3c7cac414f64e1786276362e5dc988f7a7bb269eb48429fce","kind":"looseFn","profile":"ordinaryAliasSloppy"}],
  ["test/language/statements/function/S13.2.1_A6_T3.js",{"sha256":"d2925ef9f303238165fe9b487702dccba0f80e895f07c2f206a2679632072627","kind":"fixed","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.1_A6_T4.js",{"sha256":"678cd25dd935d38aed9eb3eb3241c581a0ea9fd8b5d6aaf970c68e0910f0f221","kind":"fixedFn","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A15_T1.js",{"sha256":"b6394155d3737d5154e85877225bfc6f2af65c220f50c3cf5f7ed53a774aaae4","kind":"local","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A15_T2.js",{"sha256":"3216dbd8c4b50d65039a51e6b9da974d7e940bd0c4e249d75c260d74beb9bc44","kind":"shared","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A15_T3.js",{"sha256":"f180eaa8ed52ebf8c3548ab173d8b5f53c5094e4c044dbdca290743a3cc34548","kind":"local","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A15_T4.js",{"sha256":"093d8135614b9a48063ce89c08296139341f221c5a87e9ca64c96da0f1bd1a09","kind":"shared","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A16_T1.js",{"sha256":"1f9823565bf174f34bcec7f8a37e38e91e8f304389061342a8baeb869b23c6a7","kind":"inline","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A16_T2.js",{"sha256":"ff7c7abbf70b788de9eddea8c711ba86e6d3f033af43a71e71a4af80f62be25f","kind":"inlineArg","profile":"ordinaryAlias"}],
  ["test/language/statements/function/S13.2.2_A16_T3.js",{"sha256":"53d9c56dd9ac76293eaccbb0e21d5e4880a6266de5f6323817b18d2970e6fa09","kind":"override","profile":"ordinaryAlias"}],
]);


const profiles = new Map([
  ["ordinaryAlias",{flags:[],modes:["sloppy","strict"]}],
  ["ordinaryAliasSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const { verifyEval, requireSource, trace } = pinned(cases,profiles);
export { verifyEval };

function named(path,f,name,n,fnProto,objectProto) {
  assert.equal(typeof f,"function",path);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",n,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}

// Only the additional disposable realm instruments the very first
// write. The original receiver is no longer accessible at Script exit.
function inspectOverride(ctx,path) {
  const root = ctx.Object.prototype;
  const fnProto = ctx.Function.prototype;
  let initial, count = 0;
  assert.equal(Object.hasOwn(root,"prop"),false,path);
  Object.defineProperty(root,"prop",{
    configurable:true,
    set(value) {
      assert.equal(count++,0,path);
      assert.equal(value,5,path);
      initial = this;
      assert.equal(Reflect.deleteProperty(root,"prop"),true,path);
      Object.defineProperty(this,"prop",{value,writable:true,enumerable:true,configurable:true});
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,1,path);
    assert.notEqual(initial,ctx.__obj,path);
    expectData(path,initial,"prop",5,true,true,true);
    const C = Object.getPrototypeOf(initial).constructor;
    named(path,C,"__func",1,fnProto,root);
    assert.equal(C.prototype,Object.getPrototypeOf(initial),path);
    expectData(path,ctx.__obj,"feat",6,true,true,true);
    assert.equal("__func" in ctx,false,path);
  };
}

const argumentsByValue = new Map([
  ["number",["foo",7,1]],["text",["foo","whiskey gogo",1]],
  ["pi",["PI",3.14,0]],["e",["E",2.74,0]]
]);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const k = spec.kind;
  const root = ctx.Object.prototype, fnProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path), complete = sameChecks(ctx,path,[]);
  const names = Reflect.ownKeys(ctx);
  const fn = (f,key,n) => named(path,f,key,n,fnProto,root);
  const own = (obj,key,value) => expectData(path,obj,key,value,true,true,true);
  const global = (x,v,c = false) => expectData(path,ctx,x,v,true,true,c);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    if (k === "named") {
      fn(ctx.f1,"f1",0);
    } else if (k === "chain") {
      assert.deepEqual(Reflect.ownKeys(ctx),names,path);
    } else if (argumentsByValue.has(k)) {
      const [key,value,n] = argumentsByValue.get(k);
      fn(ctx.__func,"__func",n);
      assert.equal(Object.getPrototypeOf(ctx.__obj),root,path);
      assert.deepEqual(Reflect.ownKeys(ctx.__obj),[key],path);
      own(ctx.__obj,key,value);
    } else if (["fixed","fixedFn","loose","looseFn"].includes(k)) {
      const loose = k.startsWith("loose");
      global("__func",ctx.__func,k === "looseFn");
      fn(ctx.__func,"__func",2);
      global("x",1);
      global("y",2,loose);
      global("a","AB");
      global("b","SAM",loose);
    } else if (k === "shared" || k === "local") {
      fn(ctx.__FACTORY,"__FACTORY",0);
      if (k === "shared") global("obj",ctx.__obj);
      else assert.equal("obj" in ctx,false,path);
      const out = ctx.__obj;
      assert.equal(Object.getPrototypeOf(out),root,path);
      assert.notEqual(out.slot,out,path);
      assert.equal(Object.getPrototypeOf(out.slot),ctx.__FACTORY.prototype,path);
      own(out,"prop","A");
      own(out,"slot",out.slot);
      own(out.slot,"prop",1);
    } else if (k === "inline" || k === "inlineArg") {
      assert.equal("__func" in ctx,false,path);
      const p = Object.getPrototypeOf(ctx.__obj);
      fn(p.constructor,"__func",k === "inline" ? 0 : 1);
      assert.equal(p.constructor.prototype,p,path);
      own(ctx.__obj,"prop",k === "inline" ? 1 : 5);
    } else {
      assert.equal(k,"override",path);
      assert.equal("__func" in ctx,false,path);
      assert.equal(Object.getPrototypeOf(ctx.__obj),root,path);
      assert.equal("prop" in ctx.__obj,false,path);
      own(ctx.__obj,"feat",6);
      trace(row,mode,spec,source,realm => inspectOverride(realm,path));
    }
  };
}
export const ordinaryAlias = makeObserver(select(cases,"ordinaryAlias"),monitor);
export const ordinaryAliasSloppy = makeObserver(select(cases,"ordinaryAliasSloppy"),monitor);
