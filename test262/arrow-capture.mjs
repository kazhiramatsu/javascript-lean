import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

import { expectData, ordinary } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/arrow-function/cannot-override-this-with-thisArg.js",{"sha256":"1b0b91f8ad959a9ab88aaa3acb1ad694b84a6b1dffef2d22cdef7042ad94e34b","kind":"forEach","probes":2,"profile":"arrowCapture"}],
  ["test/language/expressions/arrow-function/lexical-arguments.js",{"sha256":"1343ec397a456e9bec7011e3692e5dd7cb602a69c6d08b5f819acd04ce057aa1","kind":"arguments","probes":1,"profile":"arrowCapture"}],
  ["test/language/expressions/arrow-function/lexical-bindings-overriden-by-formal-parameters-non-strict.js",{"sha256":"63061fa738408f6f907190f4aa0bea7dbdceaac24dcf54f4f1243c58ca9295d9","kind":"shadow","probes":1,"profile":"arrowCaptureSloppy"}],
  ["test/language/expressions/arrow-function/lexical-new.target-closure-returned.js",{"sha256":"db7cdf1946a07d5dfc3ec2379de90a9aa11ce77ae092736a303d78cea9d184fe","kind":"storedTarget","probes":1,"profile":"arrowCapture"}],
  ["test/language/expressions/arrow-function/lexical-new.target.js",{"sha256":"2cf50e8c18cfca55ae0087de340dd58e43aa16e350c28a7b031b2b4577cced7c","kind":"immediateTarget","probes":2,"profile":"arrowCapture"}],
  ["test/language/expressions/arrow-function/lexical-this.js",{"sha256":"67198284ac6a97a5c5636832c536c565166c7d4114d1820c6b7264346779e039","kind":"receiver","probes":4,"profile":"arrowCapture"}],
]);


const allNames = ["F","f","usurper","calls","functionInvocationCount","newInvocationCount"];
const expectedNames = {
  arguments:["f"],shadow:["f"],storedTarget:["F","f"],
  receiver:["F","usurper","f"],immediateTarget:["F","functionInvocationCount","newInvocationCount"],
  forEach:["calls","usurper"]
};

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  if (kind === "shadow") assert.equal(mode,"sloppy",path);
  const root = ctx.Object.prototype;
  const proto = ctx.Function.prototype;
  const global = ctx.globalThis;
  const clean = noFailure(ctx,path);
  let seen = 0;
  function observe(fn,self,args,which) {
    assert.ok(seen < probes,path);
    if (which === "bare") {
      assert.equal(kind,"arguments",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
    } else {
      assert.equal(args.length,2,path);
      if (kind === "forEach" && !seen) {
        assert.equal(which,"notSameValue",path);
        assert.equal(ctx.calls,1,path);
        assert.equal(args[0],global,path);
        assert.equal(args[1],ctx.usurper,path);
        assert.notEqual(args[0],args[1],path);
      } else {
        assert.equal(which,"sameValue",path);
        const wanted = kind === "shadow" ? 2 : kind === "receiver" ? ctx.f :
          kind === "immediateTarget" && !seen ? 2 : 1;
        assert.equal(args[0],wanted,path);
        assert.equal(args[1],wanted,path);
      }
    }
    seen++;
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    return out;
  }
  for (const name of ["sameValue","notSameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,self,args) { return observe(fn,self,args,name); }
    });
  }
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) { return observe(fn,self,args,"bare"); }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    const names = expectedNames[kind];
    bindings(ctx,path,allNames,new Map(names.map(name => [name,ctx[name]])));
    if (names.includes("F")) {
      const f = ctx.F;
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),proto,path);
      expectData(path,f,"name","F",false,false,true);
      expectData(path,f,"length",0,false,false,true);
      expectData(path,f,"prototype",f.prototype,true,false,false);
      assert.equal(Object.getPrototypeOf(f.prototype),root,path);
      expectData(path,f.prototype,"constructor",f,true,false,true);
      if (kind === "immediateTarget") {
        assert.equal(ctx.functionInvocationCount,2,path);
        assert.equal(ctx.newInvocationCount,1,path);
      } else {
        assert.equal(Object.getPrototypeOf(ctx.f),f.prototype,path);
        const arrow = ctx.f.af;
        expectData(path,ctx.f,"af",arrow,true,true,true);
        assert.equal(typeof arrow,"function",path);
        assert.equal(Object.getPrototypeOf(arrow),proto,path);
        assert.equal(Object.hasOwn(arrow,"prototype"),false,path);
        expectData(path,arrow,"name","",false,false,true);
        expectData(path,arrow,"length",1,false,false,true);
      }
    } else if (kind === "forEach") {
      assert.equal(ctx.calls,1,path);
    } else {
      ordinary(path,ctx.f,proto,root);
    }
    if (names.includes("usurper")) {
      assert.equal(Object.getPrototypeOf(ctx.usurper),root,path);
      assert.equal(Reflect.ownKeys(ctx.usurper).length,0,path);
      assert.notEqual(ctx.usurper,global,path);
      if (kind === "receiver") assert.notEqual(ctx.usurper,ctx.f,path);
    }
    assert.equal(Object.hasOwn(ctx,"arguments"),false,path);
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,spec]) => spec.profile === name)),monitor);
}
export const arrowCapture = profile("arrowCapture");
export const arrowCaptureSloppy = profile("arrowCaptureSloppy");
