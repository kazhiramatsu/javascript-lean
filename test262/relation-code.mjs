import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/in/S11.8.7_A1.js",{sha256:"78530cc817deb2fa76c90c8c22a7263f4213215dc4c1cd245806c5f26230f072",profile:"relationCode",dynamic:true,kind:"member",probes:10}],
  ["test/language/expressions/instanceof/S11.8.6_A1.js",{sha256:"45914c02cbd727cda3b5376e50a426cfc5b763237fc3bf04d454049f3a5a23e2",profile:"relationCode",dynamic:true,kind:"instance",probes:10}],
  ["test/language/expressions/instanceof/S11.8.6_A7_T3.js",{sha256:"d5d4714bbefb8c77a5252fde5c1a67107704cb7df30a04c876948f4ebeb9e27f",profile:"relationCode",dynamic:true,kind:"ctor",probes:2}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T1.js",{sha256:"57bb76d410e8659de605c9254026a6a59b94710ea792e7b30107e547b1198a62",profile:"relationCode",dynamic:true,kind:"number",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T2.js",{sha256:"8b8e5b196b6e99198911c551c141179733f257faacf02ae55cf02d1d1712a673",profile:"relationCode",dynamic:true,kind:"string",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T3.js",{sha256:"060dff9bbb8b6299af40d91e847848cf1da865421b5997581cd16f8294137de1",profile:"relationCode",dynamic:true,kind:"true",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T4.js",{sha256:"bfc728150ffc233fdd3b2a8c4eb398296378ab51a866de7401c2263e31731e5f",profile:"relationCode",dynamic:true,kind:"false",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T5.js",{sha256:"da990fab0b55fde45b22e71bd4c4dd88ac3b701929d100ea6d3033bc8aa73a07",profile:"relationCode",dynamic:true,kind:"void",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T6.js",{sha256:"605c514353aa5b351f929a3f6162a0678f31ea765a7db68a6d0163b79d9b28c0",profile:"relationCode",dynamic:true,kind:"null",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T7.js",{sha256:"18414212ee734ad595d620033184c017f9f19472a8cc25b7308a467503b23d4b",profile:"relationCode",dynamic:true,kind:"undefined",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A1_T8.js",{sha256:"ec93a43c8cab45d9b00e25f8a40c49d60b5dfafb2bc032faf845acfb86c29745",profile:"relationCode",dynamic:true,kind:"hoisted",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A2_T2.js",{sha256:"4147bfdbe66766e3cc0246cfaa6eb33c99228fdec49d8828c1f21de7e93eb90c",profile:"relationCode",dynamic:true,kind:"noProto",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A2_T5.js",{sha256:"902f8311c84d63b78c2949d8a2a0c2a42e2ca545c9cba424ce87f84447f81b11",profile:"relationCode",dynamic:true,kind:"retained",probes:3}],
  ["test/language/expressions/instanceof/S15.3.5.3_A2_T6.js",{sha256:"24743ac24b670139181b9947ea2f4d08bbaf97904c3bc3955a513ed6ea778387",profile:"relationCode",dynamic:true,kind:"function",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A3_T1.js",{sha256:"46e223623287f7a65fa1bb3adf84ad73893925ac9aa930fc762befdbb35ab03b",profile:"relationCode",dynamic:true,kind:"init",probes:1}],
  ["test/language/expressions/instanceof/S15.3.5.3_A3_T2.js",{sha256:"99f214be746b421eca36a065491710f5bcd1863e505f7b45da68da22ce6d8735",profile:"relationCode",dynamic:true,kind:"reparent",probes:2}],
]);
const profiles = new Map([["relationCode",{flags:[],modes:["sloppy","strict"]}]]);
const { permitsEval, verifyEval, requireSource, trace } = pinned(cases,profiles);
export { permitsEval, verifyEval };

function directReads(ctx,row,spec) {
  const { path } = row;
  const name = spec.kind === "member" ? "Number" : "Object";
  const reads = [];
  // The eval getter returns the original intrinsic. Wrapping eval itself
  // would silently turn a direct eval into an indirect call.
  for (const key of ["eval",name]) {
    const value = ctx[key];
    Object.defineProperty(ctx,key,{
      configurable:true,get() { reads.push(key); return value; }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(reads.length,2*spec.probes,path);
    for (let i=0;i<reads.length;i++) assert.equal(reads[i],i%2 ? name : "eval",path);
  };
}

function install(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const { path } = row, { kind } = spec;
  const clean = noFailure(ctx,path);
  const { Object: O, Function: F, eval: intrinsic, Number: N } = ctx;
  const proto = (x,p) => assert.equal(Object.getPrototypeOf(x),p,path);
  const data = (x,k,v) => expectData(path,x,k,v,true,true,true);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    assert.equal(ctx.Object,O,path);
    assert.equal(ctx.Number,N,path);
    assert.equal(ctx.Function,F,path);
    if (kind === "member" || kind === "instance") {
      // Retain the first observation unchanged. Count lookup order in a
      // second eligible realm with the same original source and harness.
      trace(row,mode,spec,source,other => directReads(other,row,spec));
      return;
    }
    const fn = kind === "ctor" ? ctx.__func : kind === "reparent" ? ctx.FAKEFACTORY : ctx.FACTORY;
    assert.equal(typeof fn,"function",path);
    proto(fn,F.prototype);
    assert.equal(fn.constructor,F,path);
    expectData(path,fn,"name","anonymous",false,false,true);
    const parameter = ["number","string","true","false","void","null","undefined","hoisted"].includes(kind);
    expectData(path,fn,"length",Number(parameter),false,false,true);
    const slot = (v) => expectData(path,fn,"prototype",v,true,false,false);
    if (kind === "retained") {
      slot(undefined);
      const saved = Object.getPrototypeOf(ctx.instance);
      proto(saved,O.prototype);
      data(saved,"name","fairy");
      expectData(path,saved,"constructor",fn,true,false,true);
      data(ctx.instance,"prop",1);
      assert.equal(Object.hasOwn(ctx.instance,"name"),false,path);
      assert.equal(ctx.instance.name,"fairy",path);
      assert.equal(ctx.instance.constructor,fn,path);
    } else if (kind === "noProto") {
      slot(undefined);
      proto(ctx.obj,O.prototype);
    } else if (kind === "function") {
      slot("error");
    } else if (kind === "reparent") {
      slot(O.prototype);
      proto(ctx.fakeinstance,O.prototype);
      assert.equal(ctx.fakeinstance.constructor,O,path);
    } else {
      assert.ok(parameter || kind === "ctor" || kind === "init",path);
      const p = fn.prototype;
      slot(p); proto(p,O.prototype);
      expectData(path,p,"constructor",fn,true,false,true);
      if (kind === "hoisted") expectData(path,ctx,"x",undefined,true,true,false);
      if (kind === "init") {
        proto(ctx.instance,p);
        data(ctx.instance,"name","root");
        data(p,"type",1);
      }
    }
  };
}

export const relationCode = makeObserver(cases,install);
