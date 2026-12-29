import assert from "node:assert/strict";
import { noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/types/object/S8.6.2_A1.js",{"sha256":"cd2ebb9c0f0c71aa8119d7b47bc8bd92b44d6944345109464a7f8089039fbdaa","profile":"referenceLineage","kind":"replacement","probes":0}],
  ["test/language/types/object/S8.6.2_A4.js",{"sha256":"a6ecbade4f3733d7b6ad4d44662b3b934ca15f06e5ab839452e30d4153454eba","profile":"referenceLineage","kind":"instance","probes":0}],
  ["test/language/types/object/S8.6.2_A6.js",{"sha256":"4a396c2a2d9ae32c50b51e2e32fb8b8acbd6edfa19f7577f1f323f1000621242","profile":"referenceLineage","kind":"constructor","probes":0}],
  ["test/language/types/object/S8.6.2_A7.js",{"sha256":"c13fdfefcba57ef42b0278dfb30ad45e33f95cf9f4030dc70430479ebb5793fb","profile":"referenceLineage","kind":"math","probes":1}],
  ["test/language/types/object/S8.6.2_A8.js",{"sha256":"0c92e702f4e4cdd08b5058e206af0532161c6ace2e3319ad45065a29ceb4e967","profile":"referenceLineage","kind":"closed","probes":0}],
]);

const profiles = new Map([["referenceLineage",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

function install(ctx,path,spec,record) {
  const root = ctx.Object.prototype;
  const func = ctx.Function.prototype;
  const number = ctx.Number.prototype;
  const valueOf = number.valueOf;
  const error = ctx.TypeError;
  const descriptor = Object.getOwnPropertyDescriptor(root,"__proto__");
  const calls = [];
  const clear = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  if (record && spec.kind === "replacement") {
    root.isPrototypeOf = new Proxy(root.isPrototypeOf,{
      apply(fn,self,args) {
        const answer = Reflect.apply(fn,self,args);
        calls.push({self,args:[...args],answer});
        return answer;
      }
    });
  }
  if (record && spec.kind === "closed" && descriptor !== undefined) {
    assert.equal(typeof descriptor.set,"function",path);
    Object.defineProperty(root,"__proto__",{...descriptor,set:new Proxy(descriptor.set,{
      apply(fn,self,args) {
        try { return Reflect.apply(fn,self,args); }
        catch (thrown) {
          calls.push({self,args:[...args],thrown});
          throw thrown;
        }
      }
    })});
  }
  const data = (name,parent=root) => {
    const x = ctx[name];
    expectData(path,ctx,name,x,true,true,false);
    assert.equal(Object.getPrototypeOf(x),parent,path);
    return x;
  };
  return result => {
    clear();
    assert.equal(result,undefined,path);
    switch (spec.kind) {
      case "replacement": {
        const plain = data("__obj");
        const replacement = data("protoObj");
        const ctor = data("FooObj",func);
        assert.equal(typeof ctor,"function",path);
        expectData(path,ctor,"prototype",replacement,true,false,false);
        const old = Object.getPrototypeOf(ctx.obj__);
        const before = data("obj__",old);
        const after = data("__foo",replacement);
        assert.equal(Object.getPrototypeOf(old),root,path);
        expectData(path,old,"constructor",ctor,true,false,true);
        assert.equal(new Set([plain,replacement,old,before,after]).size,5,path);
        if (record) {
          const checks = [
            [root,plain,true],[root,before,true],[old,before,true],
            [replacement,before,false],[replacement,before,false],
            [root,after,true],[replacement,after,true],[replacement,after,true]
          ];
          assert.equal(calls.length,checks.length,path);
          for (const [i,[owner,argument,status]] of checks.entries()) {
            const {self,args,answer} = calls[i];
            assert.equal(self,owner,path);
            assert.equal(args.length,1,path);
            assert.equal(args[0],argument,path);
            assert.equal(answer,status,path);
          }
        }
        break;
      }
      case "instance": {
        const o = data("__obj");
        assert.equal(Reflect.ownKeys(o).length,0,path);
        assert.equal(Object.getPrototypeOf(root),null,path);
        break;
      }
      case "constructor": {
        const obj = data("objInstance");
        const num = data("numInstance",number);
        assert.notEqual(obj,num,path);
        assert.equal(Reflect.apply(valueOf,num,[]),0,path);
        assert.equal(Object.hasOwn(obj,"constructor"),false,path);
        assert.equal(Object.hasOwn(num,"constructor"),false,path);
        break;
      }
      case "math":
        probes.throws(error);
        assert.equal(Reflect.has(ctx,"objMath"),false,path);
        break;
      case "closed": {
        const x = data("x");
        const y = data("y");
        assert.notEqual(x,y,path);
        assert.equal(Object.isExtensible(x),false,path);
        assert.equal(Object.isExtensible(y),true,path);
        assert.equal(Object.hasOwn(x,"__proto__"),false,path);
        assert.equal(Reflect.has(ctx,"err"),false,path);
        if (record) {
          assert.equal(calls.length,descriptor === undefined ? 0 : 1,path);
          if (descriptor !== undefined) {
            assert.equal(calls[0].self,x,path);
            assert.equal(calls[0].args.length,1,path);
            assert.equal(calls[0].args[0],y,path);
            assert.equal(Object.getPrototypeOf(calls[0].thrown),error.prototype,path);
          }
        }
        break;
      }
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const finish = install(ctx,row.path,spec,false);
  return result => {
    finish(result);
    if (spec.kind === "replacement" || spec.kind === "closed") {
      trace(row,mode,spec,source,t => install(t,row.path,spec,true));
    }
  };
}
export const referenceLineage = makeObserver(cases,monitor);
