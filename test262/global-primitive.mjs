import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Infinity/15.1.1.2-0.js",{"sha256":"edcb821e2d9649a99deaa4e9cccd33b300ae52cefcd95b346f0a74ab496501e6","kind":"descriptor","probes":3,"profile":"globalPrimitive","dynamic":false,"name":"Infinity"}],
  ["test/built-ins/Infinity/S15.1.1.2_A1.js",{"sha256":"bfa15a9ea73ca59e829934f0edac7b78fab7fbf74c6d15165a077e85b7ab03a7","kind":"numeric","probes":4,"profile":"globalPrimitive","dynamic":false,"name":"Infinity"}],
  ["test/built-ins/Infinity/S15.1.1.2_A2_T2.js",{"sha256":"821e76eb261bad332db81054c1f2393b544d8882e2c1a5f19af81e2f97642ec4","kind":"readonly","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"Infinity"}],
  ["test/built-ins/Infinity/S15.1.1.2_A3_T2.js",{"sha256":"1db86b381d714854d30a108252fa47dfdb1482f696d78cd79e24c9117d009d0c","kind":"delete","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"Infinity"}],
  ["test/built-ins/Infinity/S15.1.1.2_A4.js",{"sha256":"89c7978b3624ecbdf697b1c795d8032dff6dd06ff55ef1d7f47f2e04c95793c9","kind":"iterate","probes":1,"profile":"globalPrimitive","dynamic":false,"name":"Infinity"}],
  ["test/built-ins/NaN/15.1.1.1-0.js",{"sha256":"97a54e67663749c192647142fec0b3e3046e4bae925323f537361c3e4086f5bd","kind":"descriptor","probes":3,"profile":"globalPrimitive","dynamic":false,"name":"NaN"}],
  ["test/built-ins/NaN/S15.1.1.1_A2_T2.js",{"sha256":"33f77fc9a57971a761f96b11af4c3c5227d01ff32492dfec12f5a2e836d6719a","kind":"readonly","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"NaN"}],
  ["test/built-ins/NaN/S15.1.1.1_A3_T2.js",{"sha256":"51c9f5a86ed00d49f57519f49f44718255abb6fa163f1855188b26b5c0cd1d9c","kind":"delete","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"NaN"}],
  ["test/built-ins/NaN/S15.1.1.1_A4.js",{"sha256":"691603b796df393f288db3b1afb0b32956550ec2b29c86572c567949020a4480","kind":"iterate","probes":1,"profile":"globalPrimitive","dynamic":false,"name":"NaN"}],
  ["test/built-ins/undefined/15.1.1.3-0.js",{"sha256":"677e9127f2f22384c719be521b10a1bd3a5013ad9f38d9ecab7606e12529e60a","kind":"descriptor","probes":3,"profile":"globalPrimitive","dynamic":false,"name":"undefined"}],
  ["test/built-ins/undefined/15.1.1.3-1.js",{"sha256":"ca6f5f6fb8a11aaf3d5464947e9930d2d32610c52d395a8e5c0ea42e5f515d12","kind":"missing","probes":2,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"undefined"}],
  ["test/built-ins/undefined/15.1.1.3-2.js",{"sha256":"9fc0aa49f1023aed2d9cd900ec5411ba485df3c7caf9daa8ed1bfc6c48777b66","kind":"alias","probes":3,"profile":"globalPrimitiveStrict","dynamic":false,"name":"undefined"}],
  ["test/built-ins/undefined/15.1.1.3-3.js",{"sha256":"09beed64b2721a1d709187ee97b9ad4ab0d4fa1a07f653f617f7cb170fbef67b","kind":"chain","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"undefined"}],
  ["test/built-ins/undefined/S15.1.1.3_A1.js",{"sha256":"10263e5bb50ff2090f7328e1c13da9561426f21b27c8ab213a495a6583671586","kind":"eval","probes":3,"profile":"globalPrimitiveEval","dynamic":true,"name":"undefined"}],
  ["test/built-ins/undefined/S15.1.1.3_A3_T2.js",{"sha256":"6e7ac6a7d142e2946890c49797a4d51104711198578f594dd155000490169ba4","kind":"deleted","probes":1,"profile":"globalPrimitiveSloppy","dynamic":false,"name":"undefined"}],
  ["test/built-ins/undefined/S15.1.1.3_A4.js",{"sha256":"2ed249fdcdabb086fe07dd33de3b4adf4581b94e0fbc09d48bf961c49739702d","kind":"iterate","probes":1,"profile":"globalPrimitive","dynamic":false,"name":"undefined"}],
]);

const profiles = new Map([
  ["globalPrimitive",{flags:[],modes:["sloppy","strict"]}],
  ["globalPrimitiveSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["globalPrimitiveStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["globalPrimitiveEval",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

function checkData(target,k,v,w,e,c,path) {
  const d = Object.getOwnPropertyDescriptor(target,k);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.ok(Object.is(d.value,v),path);
  assert.equal(d.writable,w,path);
  assert.equal(d.enumerable,e,path);
  assert.equal(d.configurable,c,path);
}

function fixed(ctx,path) {
  checkData(ctx,"NaN",NaN,false,false,false,path);
  checkData(ctx,"Infinity",Infinity,false,false,false,path);
  checkData(ctx,"undefined",undefined,false,false,false,path);
  checkData(ctx.Number,"POSITIVE_INFINITY",Infinity,false,false,false,path);
}

function keys(ctx) {
  const order = [];
  for (const k in ctx) order.push(k);
  return order;
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const finish = noFailure(ctx,path);
  fixed(ctx,path);
  const {receiver,ErrorClass} = new Script("({receiver:this, ErrorClass:TypeError})")
    .runInContext(ctx,{timeout:1000});
  const existing = keys(ctx);
  const vars = new Map();
  for (const k of ["desc","nosuchproperty","newProperty","global","x","prop"]) {
    assert.equal(k in ctx,false,path);
  }
  const checks = [];
  let descriptorCalls = 0;
  switch (spec.kind) {
    case "descriptor":
      checks.push(["sameValue",false,false],["sameValue",false,false],["sameValue",false,false]);
      ctx.Object.getOwnPropertyDescriptor = new Proxy(ctx.Object.getOwnPropertyDescriptor,{
        apply(fn,self,args) {
          assert.equal(args.length,2,path);
          assert.equal(args[0],receiver,path);
          assert.equal(args[1],spec.name,path);
          const result = Reflect.apply(fn,self,args);
          descriptorCalls++;
          assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(result),["value","writable","enumerable","configurable"],path);
          checkData(result,"value",ctx[spec.name],true,true,true,path);
          for (const k of ["writable","enumerable","configurable"]) {
            checkData(result,k,false,true,true,true,path);
          }
          vars.set("desc",result);
          return result;
        }
      });
      break;
    case "numeric":
      checks.push(["sameValue","number","number"],["sameValue",false,false],
        ["sameValue",false,false],["sameValue",Infinity,Infinity]);
      break;
    case "readonly":
      checks.push(["notSameValue","number","boolean"]);
      break;
    case "delete":
      checks.push(["sameValue",false,false]);
      break;
    case "iterate":
      vars.set("prop","prop");
      if (spec.name !== "undefined") {
        for (const k of [...existing,"prop"]) checks.push(["notSameValue",k,spec.name]);
      }
      break;
    case "missing":
      vars.set("nosuchproperty",undefined);
      checks.push(["sameValue","undefined","undefined"],["sameValue",undefined,undefined]);
      break;
    case "chain":
      vars.set("newProperty",42);
      checks.push(["sameValue",42,42]);
      break;
    case "alias":
      vars.set("global",receiver);
      checks.push(["throws",ErrorClass],["sameValue",undefined,undefined],
        ["sameValue",undefined,undefined]);
      break;
    case "eval":
      assert.ok(spec.dynamic,path);
      if (mode === "sloppy") vars.set("x",undefined);
      break;
    case "deleted":
      break;
    default:
      throw new Error("unknown global primitive script");
  }
  let seen = 0;
  for (const key of ["sameValue","notSameValue","throws"]) {
    ctx.assert[key] = new Proxy(ctx.assert[key],{
      apply(fn,self,args) {
        assert.ok(seen < checks.length,path);
        const [op,a,b] = checks[seen++];
        assert.equal(key,op,path);
        assert.equal(args.length,spec.kind === "alias" ? 2 : 3,path);
        assert.ok(Object.is(args[0],a),path);
        if (key === "throws") assert.equal(typeof args[1],"function",path);
        else assert.ok(Object.is(args[1],b),path);
        if (args.length === 3) assert.equal(typeof args[2],"string",path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  return output => {
    assert.equal(output,undefined,path);
    finish();
    fixed(ctx,path);
    assert.equal(seen,checks.length,path);
    assert.equal(descriptorCalls,spec.kind === "descriptor" ? 1 : 0,path);
    const after = keys(ctx);
    assert.deepEqual(after,[...existing,...vars.keys()],path);
    for (const [name,value] of vars) {
      checkData(ctx,name,value,true,true,name === "x",path);
    }
    if (!vars.has("x")) assert.equal("x" in ctx,false,path);
    if (spec.kind === "iterate") assert.equal(ctx.prop,after.at(-1),path);
  };
}

export const globalPrimitive = makeObserver(select(cases,"globalPrimitive"),monitor);
export const globalPrimitiveSloppy = makeObserver(select(cases,"globalPrimitiveSloppy"),monitor);
export const globalPrimitiveStrict = makeObserver(select(cases,"globalPrimitiveStrict"),monitor);
export const globalPrimitiveEval = makeObserver(select(cases,"globalPrimitiveEval"),monitor);
