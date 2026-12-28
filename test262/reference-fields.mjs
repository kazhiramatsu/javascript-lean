import assert from "node:assert/strict";
import { noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/property-accessors/S8.12.3_A1.js",{"sha256":"9442be694c75ce1011b2e168df307ba8e605e91024c861a34894ad237be2479a","profile":"referenceFields","kind":"inherited","probes":0}],
  ["test/language/expressions/property-accessors/S8.12.3_A2.js",{"sha256":"e7eed0fd8552d9328c2ed2c7376dcdb0544b60d5fa93f9be479dbeadb8fc094a","profile":"referenceFields","kind":"missing","probes":0}],
  ["test/language/expressions/property-accessors/S8.12.3_A3.js",{"sha256":"7210b9156cbc80e57419d6662d62f019947db21f2f16d0a2a1bbf66fd54c839b","profile":"referenceFields","kind":"keys","probes":0}],
  ["test/language/types/object/S8.6.2_A2.js",{"sha256":"f2dd7badb1469191e3e61d2126ca0ed1ee7e783e3a91d8b29803abd4271df71b","profile":"referenceFields","kind":"shadow","probes":0}],
  ["test/language/types/reference/8.7.2-3-1-s.js",{"sha256":"91416010773e05cf1c6aae63b82ca4c2ed590d8e9e2c726a3eb7df0a42163af7","profile":"referenceFields","kind":"evalKey","probes":0}],
  ["test/language/types/reference/8.7.2-8-s.js",{"sha256":"9dede9a0f4a915a979dc0523d057735d46e43180a12b3f44c4e7e71012419019","profile":"referenceFields","kind":"added","probes":1}],
  ["test/language/types/reference/S8.7_A1.js",{"sha256":"449c201b3ee5951c0fb5c6c7026f2d4a4adaffccd681cb1758b83c65e1034bd4","profile":"referenceFields","kind":"alias","probes":0}],
  ["test/language/types/reference/S8.7_A7.js",{"sha256":"a308b14ce71e909e844b4e3e85b172c99f1606746a135df66165ea923b490e92","profile":"referenceFields","kind":"argument","probes":0}],
]);

const profiles = new Map([["referenceFields",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource} = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const root = ctx.Object.prototype;
  const proto = ctx.Function.prototype;
  const evalFunction = ctx.eval;
  const clear = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  function ordinary(name,parent=root) {
    const o = ctx[name];
    expectData(path,ctx,name,o,true,true,false);
    assert.equal(Object.getPrototypeOf(o),parent,path);
    return o;
  }
  function fn(name,n) {
    const f = ordinary(name,proto);
    assert.equal(typeof f,"function",path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    return f;
  }
  const field = (o,k,v) => expectData(path,o,k,v,true,true,true);
  return result => {
    clear();
    assert.equal(result,spec.kind === "evalKey" && mode === "strict" ? "use strict" : undefined,path);
    assert.equal(ctx.eval,evalFunction,path);
    switch (spec.kind) {
      case "inherited": {
        const {prototype:p} = fn("FooObj",0);
        const o = ordinary("__obj",p);
        assert.equal(Object.hasOwn(o,"propFoo"),false,path);
        field(p,"propFoo","some");
        break;
      }
      case "missing":
        assert.equal(Reflect.has(ordinary("__obj"),"propFoo"),false,path);
        break;
      case "keys": {
        const m = ordinary("__map");
        assert.equal(Reflect.ownKeys(m).length,3,path);
        field(m,"shape","cube");
        field(m,"5","five");
        field(m,"6","six");
        break;
      }
      case "shadow": {
        const {prototype:p} = fn("FooObj",0);
        const o = ordinary("foo",p);
        const another = ordinary("foo__",p);
        assert.notEqual(o,another,path);
        assert.equal(Object.hasOwn(another,"prop"),false,path);
        field(p,"prop","some");
        field(o,"prop",true);
        break;
      }
      case "evalKey":
        field(ordinary("o"),"eval",42);
        break;
      case "added":
        probes.same(11,"_8_7_2_8.b");
        field(ordinary("_8_7_2_8"),"b",11);
        break;
      case "alias": {
        const o = ordinary("obj");
        assert.equal(o,ordinary("objRef"),path);
        field(o,"oneProperty",true);
        break;
      }
      case "argument": {
        fn("populateAge",1);
        const n = ordinary("n");
        assert.equal(n,ordinary("m"),path);
        field(n,"age",50);
        assert.equal(Reflect.has(ctx,"person"),false,path);
        break;
      }
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

export const referenceFields = makeObserver(cases,monitor);
