import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/dstr/ary-ptrn-elem-id-static-init-await-valid.js",{"sha256":"d7baaaa7ac7b00b7e7ed00293d870b04da13724ac1e2529d8c967443f1377323","kind":"varArray"}],
  ["test/language/statements/variable/dstr/obj-ptrn-elem-id-static-init-await-valid.js",{"sha256":"f876267f554ffabad10ef5821adcd56470f74ddca54b1acfbef8bfa9afe59a8d","kind":"varObject"}],
  ["test/language/statements/class/static-init-await-binding-valid.js",{"sha256":"8dc65fa4233528325855abdae9c67aea2aa4f86b49741164907eaaf257acc805","kind":"class"}],
  ["test/language/statements/const/static-init-await-binding-valid.js",{"sha256":"07fb7533d58ea525938c2820b9a98c5f4e15d7e313e2aaacaa3a9d9e6d191d07","kind":"const"}],
  ["test/language/statements/function/static-init-await-binding-valid.js",{"sha256":"9cd1c0730cedfcaf26a9b16bc79b79c9216e9453156ce5bf646ca60cbbe20393","kind":"function"}],
  ["test/language/statements/let/static-init-await-binding-valid.js",{"sha256":"faa1272ae1fb11644a8885947ee1d719e30e2faffe51d74f1dccde7511a123bd","kind":"let"}],
  ["test/language/statements/try/static-init-await-binding-valid.js",{"sha256":"4b8cee1307eff6ec17087b09a77d712d732563607cec3b430719c027d3984e3d","kind":"try"}],
  ["test/language/statements/using/static-init-await-binding-valid.js",{"sha256":"9e2f73d86446add666a83692d6215a7a0269a9eb5d78bd5b8f2379c4244d8c38","kind":"using"}],
  ["test/language/statements/variable/static-init-await-binding-valid.js",{"sha256":"d2324e91d1f1e0242a0405c6666c606d7f4583eaafe5ede7dc046b66ed7ee050","kind":"variable"}],
]);


function property(object,key,value,writable,configurable,path) {
  const d = Object.getOwnPropertyDescriptor(object,key);
  assert.ok(d,path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,configurable,path);
}

function observe(ctx,row,mode) {
  const { path } = row;
  assert.equal(Object.hasOwn(ctx,"C"),false,path);
  assert.equal(Object.hasOwn(ctx,"await"),false,path);
  return result => {
    // A class declaration has an empty completion. The preceding strict
    // directive contributes the last nonempty value of the statement list.
    assert.equal(result,mode === "strict" ? "use strict" : undefined,path);
    assert.equal(Object.hasOwn(ctx,"C"),false,path);
    assert.equal(Object.hasOwn(ctx,"await"),false,path);
    // Read the lexical binding with a fixed host Script. String
    // compilation remains disabled inside the observed realm.
    const C = new Script("C").runInContext(ctx,{timeout:1000});
    assert.equal(typeof C,"function",path);
    assert.equal(Object.getPrototypeOf(C),ctx.Function.prototype,path);
    assert.equal(Object.getPrototypeOf(C.prototype),ctx.Object.prototype,path);
    assert.equal(Reflect.ownKeys(C).length,3,path);
    assert.equal(Reflect.ownKeys(C.prototype).length,1,path);
    property(C,"name","C",false,true,path);
    property(C,"length",0,false,true,path);
    property(C,"prototype",C.prototype,false,false,path);
    property(C.prototype,"constructor",C,true,true,path);
  };
}

export const observer = makeObserver(new Map([...cases].filter(([,s]) => s.kind !== "using")),observe);
export const usingObserver = makeObserver(new Map([...cases].filter(([,s]) => s.kind === "using")),observe);
