import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/class/cpn-class-expr-accessors-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"8a6627988e98cbe86471d46061715fe0cfb4ff43e9cd0f36549f38aa6bb79f6e","kind":"accessors","profile":"computedAsync","probes":8}],
  ["test/language/expressions/class/cpn-class-expr-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"63b9fa7914a1def01a5da3adb26ef9229de980dedd37b3af7d9d79cc1fa765d8","kind":"methods","profile":"computedAsync","probes":4}],
  ["test/language/expressions/class/cpn-class-expr-fields-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"35ee4ef88313a16980b5481fd5697fc6f65debbcf6bea75b08b42c2cfb405b22","kind":"fields","profile":"computedAsync","probes":4}],
  ["test/language/expressions/class/cpn-class-expr-fields-methods-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"21dab9468b7cd9c442149f95991c947e532dfe5f40bc4325f428aa8df7bff2e9","kind":"arrows","profile":"computedAsync","probes":4}],
  ["test/language/expressions/object/cpn-obj-lit-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"bada7598dbbf4ead1e0267e346813df6b551c2d0d2e429f8e97d4bfd80940d94","kind":"object","profile":"computedAsync","probes":2}],
  ["test/language/statements/class/cpn-class-decl-accessors-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"bccccc1c078bc0237adf38c1ce78c38e679264a8c65c6543539450f0d52f2ba3","kind":"accessors","profile":"computedAsync","probes":8}],
  ["test/language/statements/class/cpn-class-decl-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"0a556e281a7695df9a61cd8661f7975fe65d414843bd3b7f8b9fb2f6d8d3d07c","kind":"methods","profile":"computedAsync","probes":4}],
  ["test/language/statements/class/cpn-class-decl-fields-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"ed279fc4d9fa57d2bc0dd0bb1698cc8efef22a8ba804fb2d3e43de18b92859d2","kind":"fields","profile":"computedAsync","probes":4}],
  ["test/language/statements/class/cpn-class-decl-fields-methods-computed-property-name-from-async-arrow-function-expression.js",{"sha256":"6aa0d28c986a0e6fefc2f5f4487ffdff44b9c6b612c76ba7e6c8104ae1f1e9b9","kind":"arrows","profile":"computedAsync","probes":4}],
]);

function read(ctx,code) {
  return new Script(code,{filename:"computed-async-readback.js"})
    .runInContext(ctx,{timeout:1000});
}

// The only arguments to read() are fixed lexical probes. The original
// Script checks values. This additional observation checks descriptor owner,
// attributes and callable receiver placement without invoking user code.
export function captureComputed(ctx,path,{kind,probes},key,expected) {
  const clean = noFailure(ctx,path);
  const finish = sameChecks(ctx,path,Array.from({length:probes},()=>[expected,expected]));
  const functionProto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  function callable(f,n) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),functionProto,path);
    expectData(path,f,"length",n,false,false,true);
    assert.equal(Object.hasOwn(f,"prototype"),false,path);
  }
  function checkMember(o) {
    const d = Object.getOwnPropertyDescriptor(o,key);
    assert.ok(d,path);
    if (kind === "accessors") {
      assert.equal(d.enumerable,false,path);
      assert.equal(d.configurable,true,path);
      assert.equal("value" in d,false,path);
      callable(d.get,0);
      callable(d.set,1);
      assert.notEqual(d.get,d.set,path);
      return;
    }
    if (kind === "object" || kind === "fields") {
      expectData(path,o,key,expected,true,true,true);
    } else {
      assert.ok(kind === "arrows" || kind === "methods",path);
      expectData(path,o,key,d.value,true,kind === "arrows",true);
      callable(d.value,0);
    }
  }
  return result => {
    finish();
    clean();
    assert.equal(result,undefined,path);
    if (kind === "object") {
      const o = read(ctx,"o");
      assert.equal(Object.getPrototypeOf(o),objectProto,path);
      checkMember(o);
    } else {
      const [C,c] = read(ctx,"[C,c]");
      assert.equal(typeof C,"function",path);
      assert.equal(Object.getPrototypeOf(C),functionProto,path);
      assert.equal(Object.getPrototypeOf(C.prototype),objectProto,path);
      assert.equal(Object.getPrototypeOf(c),C.prototype,path);
      const own = kind === "fields" || kind === "arrows";
      assert.equal(Object.hasOwn(own ? C.prototype : c,key),false,path);
      checkMember(own ? c : C.prototype);
      checkMember(C);
    }
  };
}

function install(ctx,row,mode,spec) {
  const key = "async () => {}";
  assert.equal(read(ctx,"String(async () => {})"),key,row.path);
  return captureComputed(ctx,row.path,spec,key,1);
}

export const computedAsync = makeObserver(cases,install);
