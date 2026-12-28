import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { orderedThrows } from "./eval-syntax.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/arrow-function/lexical-super-call-from-within-constructor.js",{"sha256":"ba440a921cfae204a5ee1ba636d54ae4d49ae8f07636747ba07f3f8417d504e0","kind":"rebind","probes":2}],
  ["test/language/expressions/arrow-function/lexical-super-property-from-within-constructor.js",{"sha256":"287a6e2cc09561f8bb3bd6e9add5171cdb231b4965988128a4cfb4e3e9b5d5f9","kind":"inside","probes":1}],
  ["test/language/expressions/arrow-function/lexical-super-property.js",{"sha256":"6dac99a3f10ca91f19df358639e821ba68e2875941d9a86b6ddde31c475825a3","kind":"method","probes":1}],
  ["test/language/expressions/arrow-function/lexical-supercall-from-immediately-invoked-arrow.js",{"sha256":"538d22308451602e77ccb58e5e22c1212d5f9dd5175b6f8c57b45dfd6c4eb39c","kind":"lexical","probes":1}],
]);


const readClasses = new Script("[A,B]");
const description = 'The value of `count` is `2`, because S7 of `SuperCall : super Arguments` will call the super constructor.';

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const escaped = kind === "rebind";
  const expected = escaped || kind === "inside" ? 2 : 1;
  const name = escaped ? "b" : "bar";
  const func = ctx.Function.prototype;
  const root = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const checks = sameChecks(ctx,path,escaped ? [[2,2,description]] : [[expected,expected]]);
  const errors = new Set();
  const caught = orderedThrows(ctx,path,ctx.ReferenceError,error => {
    assert.ok(escaped,path);
    assert.equal(ctx.count,2,path);
    errors.add(error);
  });
  if (escaped) {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
      assert.equal(ctx.count,1,path);
      const before = ctx.b;
      const arrow = before.af;
      const out = Reflect.apply(fn,self,args);
      assert.equal(ctx.count,2,path);
      assert.equal(ctx.b,before,path);
      assert.equal(ctx.b.af,arrow,path);
      assert.equal(errors.size,1,path);
      return out;
    }});
  }
  const metadata = (f,x,n,parent) => {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),parent,path);
    expectData(path,f,"name",x,false,false,true);
    expectData(path,f,"length",n,false,false,true);
  };
  const method = (owner,key) => {
    const m = owner[key];
    expectData(path,owner,key,m,true,false,true);
    metadata(m,key,0,func);
    assert.equal(Object.hasOwn(m,"prototype"),false,path);
  };
  return result => {
    clean();
    checks();
    caught(escaped ? 1 : 0);
    assert.equal(1 + errors.size,probes,path);
    assert.equal(result,undefined,path);
    const [A,B] = readClasses.runInContext(ctx,{timeout:1000});
    metadata(A,"A",0,func);
    metadata(B,"B",0,A);
    assert.equal(Object.getPrototypeOf(A.prototype),root,path);
    assert.equal(Object.getPrototypeOf(B.prototype),A.prototype,path);
    for (const f of [A,B]) {
      expectData(path,f,"prototype",f.prototype,false,false,false);
      expectData(path,f.prototype,"constructor",f,true,false,true);
    }
    bindings(ctx,path,["A","B","count","bar","b"],
      new Map([["count",expected],[name,ctx[name]]]));
    const receiver = ctx[name];
    assert.equal(Object.getPrototypeOf(receiver),B.prototype,path);
    assert.equal(Object.hasOwn(receiver,"af"),escaped,path);
    if (escaped) {
      expectData(path,receiver,"af",receiver.af,true,true,true);
      metadata(receiver.af,"",1,func);
      assert.equal(Object.hasOwn(receiver.af,"prototype"),false,path);
    }
    if (kind === "inside" || kind === "method") {
      method(A.prototype,"increment");
      assert.equal(receiver.increment,A.prototype.increment,path);
    }
    if (kind === "method") method(B.prototype,"incrementer");
  };
}

export const arrowSuper = makeObserver(cases,monitor);
