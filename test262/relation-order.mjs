import assert from "node:assert/strict";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";

// 'probes' counts source-level proof obligations. The unmodified scripts
// express them as if/throw and try/catch, with no assert.js calls.
const cases = new Map([
  ["test/language/expressions/in/S11.8.7_A2.1_T1.js",{sha256:"f8c939d4f617e45ee0f6872741275b1509911489fffb57675dc1ec94dbcf8e86",profile:"relationOrder",kind:"memberNames",probes:4}],
  ["test/language/expressions/in/S11.8.7_A2.1_T2.js",{sha256:"6861e2e5069e48df459f90d3aabcfd92945711882d589456d2e9f05fd385fc1b",profile:"relationOrder",kind:"memberMissingLeft",probes:1}],
  ["test/language/expressions/in/S11.8.7_A2.1_T3.js",{sha256:"b4cca5cc397dfeabd4254cf825c809d7ff7a4b9303f582efa77306379634f10f",profile:"relationOrder",kind:"memberMissingRight",probes:1}],
  ["test/language/expressions/in/S11.8.7_A2.4_T1.js",{sha256:"bb20e04162217bcc2f7eefa2a9ec963c9ad8a4cadae5a7cba09234ac0f08f1f9",profile:"relationOrder",kind:"memberOrder",probes:2}],
  ["test/language/expressions/in/S11.8.7_A2.4_T2.js",{sha256:"7675b2e1fb2f910d883b94240b49bdf4ff9e7c0b6fe7296ece427d338dfd97c6",profile:"relationOrder",kind:"memberAbort",probes:1}],
  ["test/language/expressions/in/S11.8.7_A2.4_T3.js",{sha256:"73b9a820dc92771998b15a2f4892272233853c46b7422b09832a3c6d8a29de81",profile:"relationOrder",kind:"memberSkipped",probes:1}],
  ["test/language/expressions/in/S11.8.7_A2.4_T4.js",{sha256:"e2dca4a138a16607b425eea07c1dc076583ac8263132227a060313fb04b80ce3",profile:"relationOrderSloppy",kind:"memberLoose",probes:1}],
  ["test/language/expressions/in/S11.8.7_A3.js",{sha256:"384e11c4b41b216b5e43c0a0e530ffb99f8ebfaf73953116af54940b7045db08",profile:"relationOrder",kind:"memberType",probes:5}],
  ["test/language/expressions/in/S11.8.7_A4.js",{sha256:"8f6c34fd0e736ce74ab5a284f648fbdceedca31ea7e63745b8827b50460d1f68",profile:"relationOrder",kind:"keys",probes:4}],
  ["test/language/expressions/in/S8.12.6_A1.js",{sha256:"1d94374c18f9d259722fac8c6f31669d1ebaf1c537c2023da5636bc299005b95",profile:"relationOrder",kind:"own",probes:1}],
  ["test/language/expressions/in/S8.12.6_A2_T1.js",{sha256:"b9e2cfe2d3e5eea66d49515607b507f40786f0f4fd2815423a65566c16d95522",profile:"relationOrder",kind:"inherited",probes:1}],
  ["test/language/expressions/in/S8.12.6_A2_T2.js",{sha256:"5769a2dc62d238836a37c8f6ca56d0e33edad834a9c5b2d7eb600ed536d9a8cf",profile:"relationOrder",kind:"robin",probes:3}],
  ["test/language/expressions/in/S8.12.6_A3.js",{sha256:"21295da9626e7a05136cfd9802fcc3cae7997e61a3324ba17391892148ae0a69",profile:"relationOrder",kind:"hole",probes:4}],
  ["test/language/expressions/instanceof/S11.8.6_A2.1_T1.js",{sha256:"d276933deaa35817b011649250493d4450323ec215701e9fd8c1c6cc29c81b0f",profile:"relationOrder",kind:"instanceNames",probes:4}],
  ["test/language/expressions/instanceof/S11.8.6_A2.1_T2.js",{sha256:"82f2c9993a54e9146b81d59b46a1c9e44fe0d783477229546815e63c6e3e06cd",profile:"relationOrder",kind:"instanceMissingLeft",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A2.1_T3.js",{sha256:"8ccc6f24d7dc34ff10fc2b1faab3615fb8b1942ccdda29671b4968223a7d09d4",profile:"relationOrder",kind:"instanceMissingRight",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A2.4_T1.js",{sha256:"fc0e09a4697d186d640d831a8f9d8eb6f223abf8b34e0adc594fb6ee805a5077",profile:"relationOrder",kind:"instanceOrder",probes:2}],
  ["test/language/expressions/instanceof/S11.8.6_A2.4_T2.js",{sha256:"6a03aa54b062423aa34603115850dca21fa74544eaebe90c7f0c8bb4709551b2",profile:"relationOrder",kind:"instanceAbort",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A2.4_T3.js",{sha256:"0dedef607742bf6eab5f5f24a487a8f0f23a972114194862340c41ff5f7e4192",profile:"relationOrder",kind:"instanceSkipped",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A2.4_T4.js",{sha256:"da16b0fa9ffd4d7364b22f9829dfc0fc7455f28f88783280a058912cd058ecfa",profile:"relationOrderSloppy",kind:"instanceLoose",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A3.js",{sha256:"7933b62fe63ce21bf7375d20f863ce245ff71d551d28738aa11c9a3fb86642b4",profile:"relationOrder",kind:"instanceType",probes:5}],
  ["test/language/expressions/instanceof/S11.8.6_A4_T1.js",{sha256:"6e1eaaa6f43d3d46d486d1fe8895718f0c276252876d5dedf86901fd0d5e9486",profile:"relationOrder",kind:"boolean",probes:3}],
  ["test/language/expressions/instanceof/S11.8.6_A4_T2.js",{sha256:"9ce83470f6b1262eea3ecc0971b537db92b53e0891f92ffad64378595b6ca209",profile:"relationOrder",kind:"number",probes:3}],
  ["test/language/expressions/instanceof/S11.8.6_A4_T3.js",{sha256:"911bba9050198d367efcfc5a39fa13e782619c6cff56c2c2037ce38253762baa",profile:"relationOrder",kind:"string",probes:3}],
  ["test/language/expressions/instanceof/S11.8.6_A5_T1.js",{sha256:"f22f2eefb11117a96baa43cc72b5b975ed891b487bbcd6d51180d158a05a6c88",profile:"relationOrder",kind:"error",probes:4}],
  ["test/language/expressions/instanceof/S11.8.6_A5_T2.js",{sha256:"be45fdba1ab1364e5d9bc86dac1fb64170f7ab7c069e7bff1ffe27557a2ceff9",profile:"relationOrder",kind:"typeError",probes:4}],
  ["test/language/expressions/instanceof/S11.8.6_A6_T1.js",{sha256:"4cd485a2a37a4c1cf20fd0ff69d9da647c9ef0cab9d5e29fe1a5786571ad05b9",profile:"relationOrder",kind:"global",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A6_T2.js",{sha256:"23a4b3a7bebcf7cfa89ae09c95d20edd4e3b76bea1e7e92ddceee2ac3bb982e1",profile:"relationOrder",kind:"math",probes:1}],
  ["test/language/expressions/instanceof/S11.8.6_A6_T3.js",{sha256:"e51ccc80f4fe22d72beda3f83d3ad4a6e35fb02a64abdeeb70d0063f57b9293e",profile:"relationOrder",kind:"function",probes:3}],
  ["test/language/expressions/instanceof/S11.8.6_A6_T4.js",{sha256:"8bdac34b2e0e399c32b2dcf18ba86455ce4d538c9c9635ca914174f56947c391",profile:"relationOrder",kind:"newInstance",probes:4}],
  ["test/language/expressions/instanceof/S11.8.6_A7_T1.js",{sha256:"248258fcd635d181f01725a5d1bae620697729236ab8b13af0c91b0e603718c1",profile:"relationOrder",kind:"object",probes:2}],
  ["test/language/expressions/instanceof/S11.8.6_A7_T2.js",{sha256:"7390103f225c6a39525e0f9ba0990782bcf5bbd2843353b4c6fe98f46ae04af1",profile:"relationOrder",kind:"array",probes:2}],
]);

function install(ctx,row,mode,{ kind }) {
  const { path } = row;
  const clean = noFailure(ctx,path);
  const { Object: O, Function: F, Number: N, Boolean: B, String: S, Array: A,
          Error: E, TypeError: T, ReferenceError: R, Math: M } = ctx;
  const has = F.prototype[Symbol.hasInstance];
  const proto = (x,p) => assert.equal(Object.getPrototypeOf(x),p,path);
  const missing = name => assert.equal(Object.hasOwn(ctx,name),false,path);
  const global = (name,value,configurable=false) =>
    expectData(path,ctx,name,value,true,true,configurable);
  const field = (x,name,value) => expectData(path,x,name,value,true,true,true);
  const ctor = fn => {
    assert.equal(typeof fn,"function",path);
    proto(fn,F.prototype);
    proto(fn.prototype,O.prototype);
    expectData(path,fn.prototype,"constructor",fn,true,false,true);
  };
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(F.prototype[Symbol.hasInstance],has,path);
    switch (kind) {
      case "memberNames": global("x","MAX_VALUE"); global("y",N); break;
      case "memberMissingLeft": missing("MAX_VALUE"); break;
      case "memberMissingRight": missing("NUMBER"); break;
      case "memberOrder": global("NUMBER",N); global("max_value","none"); break;
      case "memberAbort":
      case "instanceAbort":
        ctor(ctx.x); ctor(ctx.y); assert.notEqual(ctx.x,ctx.y,path); break;
      case "memberSkipped": missing("max_value"); break;
      case "memberLoose": global("NUMBER",N,true); break;
      case "memberType":
      case "instanceType": proto(T.prototype,E.prototype); break;
      case "keys": proto(ctx.object,O.prototype); field(ctx.object,"null",1); break;
      case "own": field(ctx.__obj,"fooProp","fooooooo"); break;
      case "inherited":
        proto(ctx.__obj,O.prototype);
        assert.equal(Object.hasOwn(ctx.__obj,"valueOf"),false,path);
        assert.equal(ctx.__obj.valueOf,O.prototype.valueOf,path);
        break;
      case "robin": {
        const robin = ctx.__my__robin;
        assert.equal(ctx.Robin.prototype,ctx.__proto,path);
        proto(robin,ctx.__proto);
        proto(ctx.__proto,O.prototype);
        field(ctx.__proto,"phylum","avis");
        field(robin,"name","robin");
        assert.equal(robin.phylum,"avis",path);
        assert.equal(Object.hasOwn(robin,"phylum"),false,path);
        break;
      }
      case "hole":
        field(ctx.__obj,"hole",undefined);
        assert.equal("notexist" in ctx.__obj,false,path);
        break;
      case "instanceNames": global("OBJECT",O); proto(ctx.object,O.prototype); break;
      case "instanceMissingLeft":
      case "instanceSkipped": missing("object"); break;
      case "instanceMissingRight": missing("OBJECT"); break;
      case "instanceOrder": global("OBJECT",O); global("object",0); break;
      case "instanceLoose": global("OBJECT",O,true); break;
      case "boolean": proto(B.prototype,O.prototype); break;
      case "number": proto(N.prototype,O.prototype); break;
      case "string": proto(S.prototype,O.prototype); break;
      case "error": proto(ctx.__err,E.prototype); proto(ctx.err__,E.prototype); break;
      case "typeError": proto(ctx.__t__err,T.prototype); proto(ctx.err__t__,T.prototype); proto(T.prototype,E.prototype); break;
      case "global": assert.equal(ctx[Symbol.hasInstance],undefined,path); break;
      case "math": assert.equal(M[Symbol.hasInstance],undefined,path); break;
      case "function": ctor(ctx.MyFunct); break;
      case "newInstance": ctor(ctx.MyFunct); proto(ctx.__my__funct,ctx.MyFunct.prototype); break;
      case "object": proto(ctx.__obj,O.prototype); break;
      case "array": proto(ctx.__arr,A.prototype); break;
      default: assert.fail(path);
    }
    proto(R.prototype,E.prototype);
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === name)),install);
}

export const relationOrder = profile("relationOrder");
export const relationOrderSloppy = profile("relationOrderSloppy");
