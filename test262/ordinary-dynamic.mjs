import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/13.0-12-s.js",{"sha256":"78dc248a3bc06895d0b17022d1c0e25d5e5e13106280862761b4e59dd17ff4ca","kind":"strictCall","profile":"ordinaryDynamicStrict","dynamic":true}],
  ["test/language/statements/function/13.0-13-s.js",{"sha256":"fcba1b5681d484392dc6a0034bd70ca893de4e752d10ab7e1a4596ed258cc691","kind":"badNested","profile":"ordinaryDynamicSloppy","dynamic":true}],
  ["test/language/statements/function/13.0-14-s.js",{"sha256":"bbcf0d397d47e6d5cb44bbb7a2120df03d4ff02d13c576b93d539613bb085831","kind":"bad","profile":"ordinaryDynamicSloppy","dynamic":true}],
  ["test/language/statements/function/13.0-17-s.js",{"sha256":"0918eeb5ce504c7e7d53e35437f190d682d5175f9f05d4b899e66132a6bd561b","kind":"evalCall","profile":"ordinaryDynamicSloppy","dynamic":true}],
  ["test/language/statements/function/13.0_4-17gs.js",{"sha256":"947eddddc0bdcd38d137d6f3157e849925dcbb012872ba796fb06ebf5f730d0d","kind":"strictDeclare","profile":"ordinaryDynamicStrict","dynamic":true}],
  ["test/language/statements/function/13.1-41-s.js",{"sha256":"541858e41aafcfcfd030b1edc88bd7111bb04b165adb2e66a7efc893775a54ad","kind":"binding","profile":"ordinaryDynamicSloppy","dynamic":true}],
  ["test/language/statements/function/S13_A14_T1.js",{"sha256":"93ae7163dd61235ebfb0b4a2d5a81c1fe6016287d529b54617f7fe5eaf93ef88","kind":"declare","profile":"ordinaryDynamicSloppy","dynamic":true}],
  ["test/language/statements/function/name-unicode.js",{"sha256":"bdec3ae69b749abfa534cb3ed74bebb506070b79faaf256780101e1e41d26fd1","kind":"return","profile":"ordinaryDynamic","dynamic":true}],
]);


const profiles = new Map([
  ["ordinaryDynamic",{flags:[],modes:["sloppy","strict"]}],
  ["ordinaryDynamicStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["ordinaryDynamicSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]);
const {permitsEval,verifyEval,requireSource} = pinned(cases,profiles);
export {permitsEval,verifyEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  const intrinsic = ctx.eval, expectedError = ctx.SyntaxError;
  const fnProto = ctx.Function.prototype, root = ctx.Object.prototype;
  const clean = noFailure(ctx,path), checks = sameChecks(ctx,path,[]);
  const caught = k === "bad" || k === "badNested" || k === "binding";
  const assigned = k === "evalCall" || k === "strictCall";
  const missing = id => assert.equal(id in ctx,false,path);
  let callbacks = 0, errors = 0, guards = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,receiver,args) {
    assert.ok(caught,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expectedError,path);
    assert.equal(typeof args[1],"function",path);
    const callback = new Proxy(args[1],{apply(closure,self,actual) {
      callbacks++;
      try {
        return Reflect.apply(closure,self,actual);
      } catch (error) {
        assert.equal(Object.getPrototypeOf(error),expectedError.prototype,path);
        errors++;
        throw error;
      }
    }});
    const result = Reflect.apply(fn,receiver,[args[0],callback]);
    assert.equal(result,undefined,path);
    guards++;
    return result;
  }});
  const global = (key,value,configurable = false) =>
    expectData(path,ctx,key,value,true,true,configurable);
  const ordinary = (key,name,length,configurable = false) => {
    const f = ctx[key];
    global(key,f,configurable);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",length,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  };
  return result => {
    clean();
    checks();
    assert.equal(guards,Number(caught),path);
    assert.equal(callbacks,Number(caught),path);
    assert.equal(errors,Number(caught),path);
    assert.equal(result,k === "strictDeclare" ? "use strict" : undefined,path);
    expectData(path,ctx,"eval",assigned ? 42 : intrinsic,true,false,true);
    for (const name of ["arguments","__arg","_13_0_13_fun","_13_0_14_fun","_13_0_17_fun"]) {
      missing(name);
    }
    if (k === "strictDeclare") ordinary("_13_0_4_17_fun","anonymous",0);
    else missing("_13_0_4_17_fun");
    if (k === "strictCall") ordinary("_13_0_12_fun","anonymous",0);
    else missing("_13_0_12_fun");
    if (k === "binding") {
      const obj = ctx._13_1_41_s;
      global("_13_1_41_s",obj);
      assert.equal(Object.getPrototypeOf(obj),root,path);
      assert.equal(Reflect.ownKeys(obj).length,0,path);
    } else missing("_13_1_41_s");
    if (k === "declare") ordinary("__funcA","__funcA",1,true);
    else if (k === "return") {
      const f = ordinary("funcA","__funcA",1);
      if (mode === "sloppy") global("__funcA",f,true);
      else missing("__funcA");
    } else missing("__funcA");
    if (k !== "return") missing("funcA");
  };
}
export const ordinaryDynamic = makeObserver(select(cases,"ordinaryDynamic"),monitor);
export const ordinaryDynamicStrict = makeObserver(select(cases,"ordinaryDynamicStrict"),monitor);
export const ordinaryDynamicSloppy = makeObserver(select(cases,"ordinaryDynamicSloppy"),monitor);
