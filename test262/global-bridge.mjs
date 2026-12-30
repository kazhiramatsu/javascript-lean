import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";
import { nestedScripts } from "./global-script-host.mjs";

const cases = new Map([
  ["test/language/global-code/script-decl-func-err-non-configurable.js",{"sha256":"205b0ad0f244c474a6804570e3e5dae00899bb5f2352ce3e7e162341e89cc8be","kind":"fields","probes":10,"profile":"globalBridge","scripts":["var x; function data1() {}","var x; function data2() {}","var x; function data3() {}","var x; function accessor1() {}","var x; function accessor2() {}"],"errors":[["TypeError","writable, non-enumerable data property"],["ReferenceError","bindings not created for writable, non-enumerable data property"],["TypeError","non-writable, enumerable data property"],["ReferenceError","bindings not created for non-writable, enumerable data property"],["TypeError","non-writable, non-enumerable data property"],["ReferenceError","bindings not created for non-writable, non-enumerable data property"],["TypeError","enumerable accessor property"],["ReferenceError","bindings not created for enumerableaccessor property"],["TypeError","non-enumerable accessor property"],["ReferenceError","bindings not created for non-enumerableaccessor property"]]}],
  ["test/language/global-code/script-decl-func-err-non-extensible.js",{"sha256":"eace74ee337b4c8bb9aae2744afa57d3741f656976990f0ea9707ce7277ac779","kind":"sealedFunction","probes":2,"profile":"globalBridge","scripts":["executed = true; function test262() {}"],"errors":[["TypeError"]]}],
  ["test/language/global-code/script-decl-lex-lex.js",{"sha256":"8298350054f1c67d698bb1c7bc92a44516a9f64145fb87895328229c7c658e8c","kind":"lexical","probes":6,"profile":"globalBridge","scripts":["var x; let test262Let;","var x; let test262Const;","var x; let test262Class;"],"errors":[["SyntaxError","`let` binding"],["ReferenceError","No bindings created for script containing `let` redeclaration"],["SyntaxError","`const` binding"],["ReferenceError","No bindings created for script containing `const` redeclaration"],["SyntaxError","`class` binding"],["ReferenceError","No bindings created for script containing `class` redeclaration"]]}],
  ["test/language/global-code/script-decl-lex-restricted-global.js",{"sha256":"8436eaf4133096c5ca3c3c89c606d05f747271e4c8c8285dfcf8bc07b8fc2296","kind":"restricted","probes":2,"profile":"globalBridge","scripts":["let test262Configurable;","var x; let test262NonConfigurable;"],"errors":[["SyntaxError"],["ReferenceError"]]}],
  ["test/language/global-code/script-decl-lex-var.js",{"sha256":"800b58a1e21e17e02de259c52d075bde3bb84fec0bab2cd703b4ca74b6392ff0","kind":"vars","probes":4,"profile":"globalBridge","scripts":["var x; let test262Var;","var x; let test262Fn;"],"errors":[["SyntaxError","variable"],["ReferenceError","no bindings created (script shadowing variable)"],["SyntaxError","function"],["ReferenceError","no bindings created (script shadowing function)"]]}],
  ["test/language/global-code/script-decl-var-collision.js",{"sha256":"7d4c31f6fb7f804323bae8a2f5fce25e1193a5bd1c5a7c815fea322cec1f2e8a","kind":"collisions","probes":12,"profile":"globalBridge","scripts":["var test262Var;","function test262Var() {}","var x; var test262Let;","var x; var test262Const;","var x; var test262Class;","var x; function test262Let() {}","var x; function test262Const() {}","var x; function test262Class() {}"],"errors":[["SyntaxError","`var` on `let` binding"],["ReferenceError","no bindings created (script declaring a `var` on a `let` binding)"],["SyntaxError","`var` on `const` binding"],["ReferenceError","no bindings created (script declaring a `var` on a `const` binding)"],["SyntaxError","`var` on `class` binding"],["ReferenceError","no bindings created (script declaring a `var` on a `class` binding)"],["SyntaxError","function on `let` binding"],["ReferenceError","no bindings created (script declaring a function on a `let` binding)"],["SyntaxError","function on `const` binding"],["ReferenceError","no bindings created (script declaring a function on a `const` binding)"],["SyntaxError","function on `class` binding"],["ReferenceError","no bindings created (script declaring a function on a class binding)"]]}],
  ["test/language/global-code/script-decl-var-err.js",{"sha256":"3f8fd90578781cd2c3b00fd48629af707d69c68c063074054ad4daf73005cfd3","kind":"sealedVar","probes":2,"profile":"globalBridge","scripts":["executed = true; var test262;"],"errors":[["TypeError"]]}],
]);

const profiles = new Map([["globalBridge",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval,requireSource} = pinned(cases,profiles);
const fields = ["data1","data2","data3","accessor1","accessor2"];
const keys = ["x","executed","test262","test262Var","test262Fn","test262Let","test262Class",
  "test262Const","test262Configurable","test262NonConfigurable",...fields];

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const fnProto = ctx.Function.prototype;
  const { SyntaxError, ReferenceError, TypeError } = ctx;
  const ctor = { SyntaxError, ReferenceError, TypeError };
  const { kind } = spec;
  const noError = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const sealed = kind === "sealedVar" || kind === "sealedFunction";
  const prior = kind === "collisions" ? 2 : kind === "restricted" ? 1 : 0;
  const own = name => Object.getOwnPropertyDescriptor(ctx,name);
  const absent = name => assert.equal(name in ctx,false,path);
  const data = (name,value,writable = true,enumerable = true,configurable = false) =>
    assert.deepEqual(own(name),{ value,writable,enumerable,configurable },path);
  function callable(name) {
    const f = own(name)?.value;
    data(name,f);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    assert.equal(f.name,name,path);
    assert.equal(f.length,0,path);
    return f;
  }
  function checkFields() {
    data("data1",0,true,false);
    data("data2",0,false,true);
    data("data3",0,false,false);
    const identities = new Set();
    for (const name of fields.slice(3)) {
      const d = own(name);
      // In the pinned input both accessors are enumerable, irrespective of the prose.
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,false,path);
      for (const key of ["get","set"]) {
        assert.equal(typeof d[key],"function",path);
        assert.equal(Object.getPrototypeOf(d[key]),fnProto,path);
        assert.equal(d[key].length,0,path);
        identities.add(d[key]);
      }
    }
    assert.equal(identities.size,4,path);
  }
  for (const k of keys) absent(k);
  function check(position) {
    absent("x");
    assert.equal(Object.isExtensible(ctx),!sealed,path);
    if (sealed) {
      data("executed",false);
      absent("test262");
    }
    if (kind === "vars") {
      data("test262Var",undefined);
      callable("test262Fn");
    }
    if (kind === "collisions") {
      if (position < 2) data("test262Var",undefined);
      else callable("test262Var");
    }
    if (kind === "restricted") {
      data("test262Configurable",undefined,false,false,true);
      data("test262NonConfigurable",undefined,false,false,false);
    }
    if (kind === "fields") checkFields();
  }
  const snapshot = () => keys.map(own);
  const calls = spec.scripts.map((text,i) => {
    const failure = i < prior ? undefined : sealed || kind === "fields" ? TypeError : SyntaxError;
    let entry;
    return {
      text,failure,
      before() {
        check(i);
        entry = snapshot();
      },
      after() {
        check(i+1);
        if (failure || kind !== "collisions" || i !== 1) assert.deepEqual(snapshot(),entry,path);
      }
    };
  });
  const done = nestedScripts(ctx,path,calls);
  return result => {
    done();
    noError();
    assert.equal(result,undefined,path);
    check(calls.length);
    for (const [type,...message] of spec.errors) probes.throws(ctor[type],...message);
    if (sealed) probes.same(false);
    probes.finish(spec.probes);
    if (kind === "lexical" || kind === "collisions") {
      for (const k of ["test262Let","test262Const","test262Class"]) absent(k);
      const values = new Script("[test262Let,test262Const,test262Class]").runInContext(ctx,{timeout:1000});
      assert.equal(values.length,3,path);
      assert.equal(values[0],undefined,path);
      assert.equal(values[1],null,path);
      assert.equal(typeof values[2],"function",path);
      assert.equal(values[2].name,"test262Class",path);
      assert.equal(Object.getPrototypeOf(values[2]),fnProto,path);
      assert.equal(Object.getOwnPropertyDescriptor(values[2],"prototype").writable,false,path);
    }
  };
}
export const globalBridge = makeObserver(cases,monitor);
