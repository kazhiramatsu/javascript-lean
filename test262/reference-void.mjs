import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/types/null/S8.2_A1_T1.js",{"sha256":"6c3cebc6edf86c9f2fe8a2476046fa189d1b12282f62ae6237a7afd9a1d5a625","profile":"referenceVoid","kind":"null","probes":0}],
  ["test/language/types/null/S8.2_A1_T2.js",{"sha256":"2a70efd18b68dd7d3db10492d45b36f4779a0dd205402c8101211f4065638791","profile":"referenceVoid","kind":"null","probes":0}],
  ["test/language/types/undefined/S8.1_A1_T1.js",{"sha256":"f2c510ae544b338fbd8ed79dd324792988677596624ee19d1327026e7b286e01","profile":"referenceVoid","kind":"undefined","probes":0}],
  ["test/language/types/undefined/S8.1_A1_T2.js",{"sha256":"26c2b5499a0ea90a169b36464843c50178529d02a9485d8757c1127b70bf1e8b","profile":"referenceVoid","kind":"void","probes":0}],
  ["test/language/types/undefined/S8.1_A2_T2.js",{"sha256":"a995b2c2cd330d8e0bdde8d2c408adc4cf4d1e8c153855ac16eacc2151ec6406","profile":"referenceVoid","kind":"parameters","probes":0}],
  ["test/language/types/undefined/S8.1_A3_T1.js",{"sha256":"8f83e816f450e272ae6ea9381a3bc4e1198ed81a6ab1197c2451947eb18d6601","profile":"referenceVoid","kind":"shadow","probes":0}],
  ["test/language/types/undefined/S8.1_A3_T2.js",{"sha256":"4ae4d37ef2473f26a3af2363cb7a6aee9767d8b7cccf9e64de83f381d3870712","profile":"referenceVoidSloppy","kind":"locked","probes":0}],
  ["test/language/types/undefined/S8.1_A4.js",{"sha256":"a94623719f2f1c232c5489189afd9a650bb64ca770f80b9fead11fe9a1197fc7","profile":"referenceVoid","kind":"missing","probes":0}],
  ["test/language/types/undefined/S8.1_A5.js",{"sha256":"c97724118e8bd49b2dd41e26e704f341279a87f6c2ce93d008bc6a71b9a1d973","profile":"referenceVoid","kind":"argument","probes":0}],
]);

const profiles = new Map([
  ["referenceVoid",{flags:[],modes:["sloppy","strict"]}],
  ["referenceVoidSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);
const shadow = new Set(["null","undefined","shadow","locked"]);
const argumentsProbe = new Script("[test1(),test1(null),test1(7),test2()]");

function install(ctx,path,strict,kind) {
  const done = noFailure(ctx,path);
  const obj = ctx.Object.prototype;
  const proto = ctx.Function.prototype;
  for (const name of ["x","test","test1","test2","arg","ERROR"]) {
    assert.equal(Reflect.has(ctx,name),false,path);
  }
  expectData(path,ctx,"undefined",undefined,false,false,false);
  function ordinary(name,length) {
    const f = ctx[name];
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,ctx,name,f,true,true,false);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",length,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),obj,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
  }
  return result => {
    assert.equal(result,strict && shadow.has(kind) ? "use strict" : undefined,path);
    done();
    expectData(path,ctx,"undefined",undefined,false,false,false);
    if (kind === "null" || kind === "undefined") {
      expectData(path,ctx,"x",kind === "null" ? null : undefined,true,true,false);
    } else {
      assert.equal(Reflect.has(ctx,"x"),false,path);
    }
    if (kind === "parameters") {
      ordinary("test1",1);
      ordinary("test2",0);
      assert.notEqual(ctx.test1,ctx.test2,path);
    }
    if (kind === "argument") ordinary("test",1);
    if (kind === "missing") assert.equal(Reflect.has(obj,"newProperty"),false,path);
    assert.equal(Reflect.has(ctx,"arg"),false,path);
    assert.equal(Reflect.has(ctx,"ERROR"),false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const done = install(ctx,row.path,mode==="strict",spec.kind);
  return result => {
    done(result);
    if (spec.kind === "parameters") {
      trace(row,mode,spec,source,t => {
        const original = install(t,row.path,mode==="strict",spec.kind);
        return value => {
          original(value);
          const got = argumentsProbe.runInContext(t,{timeout:1000});
          assert.equal(got.length,4,row.path);
          assert.equal(got[0],undefined,row.path);
          assert.equal(got[1],null,row.path);
          assert.equal(got[2],7,row.path);
          assert.equal(got[3],undefined,row.path);
        };
      });
    }
  };
}
export const referenceVoid = makeObserver(select(cases,"referenceVoid"),monitor);
export const referenceVoidSloppy = makeObserver(select(cases,"referenceVoidSloppy"),monitor);
