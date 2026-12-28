import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData, ordinary } from "./annex-eval-common.mjs";
import { pinned, scripts, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/eval-code/direct/var-env-func-init-global-new.js",{"sha256":"d5081687f0d3ae270f2338e3d7f17d3873d6f4a1d61b462398c262dfb06bceba","kind":"newFn","profile":"evalGlobalSloppy","dynamic":true,"direct":true,"answer":234}],
  ["test/language/eval-code/direct/var-env-func-init-global-update-configurable.js",{"sha256":"b6506521c42d9bae24e95d58f9f22cb0f45817e741f460c0b290610dbf0947c4","kind":"config","profile":"evalGlobalSloppy","dynamic":true,"direct":true,"answer":345}],
  ["test/language/eval-code/direct/var-env-func-init-global-update-non-configurable.js",{"sha256":"f038ce808108266438427435acb0f9d4a48040b97a6e4fb7456a0073afb4a4fc","kind":"fixed","profile":"evalGlobalSloppy","dynamic":true,"direct":true,"answer":2222}],
  ["test/language/eval-code/direct/var-env-var-init-global-exstng.js",{"sha256":"805dc505c5f6f3d94c49dfd36152879ed71c00581493c3540967aee5fa268f6d","kind":"oldX","profile":"evalGlobalSloppy","dynamic":true,"direct":true,"answer":45}],
  ["test/language/eval-code/direct/var-env-var-init-global-new.js",{"sha256":"2d10d05427cfabc80433e6739c61260f6410b604c451f805dc83ae337e050762","kind":"bare","profile":"evalGlobalSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/var-env-func-init-global-new.js",{"sha256":"faa3ab5d1486de56b9cfd843f95ef5dcfad2475a8a147677f6564e4935b9f676","kind":"newFn","profile":"evalGlobal","dynamic":true,"direct":false,"answer":234}],
  ["test/language/eval-code/indirect/var-env-func-init-global-update-configurable.js",{"sha256":"b7fd1a2d4204aee259bea82a9ecd16f72966cf1c0281f5ad78bfb84dee98e230","kind":"config","profile":"evalGlobal","dynamic":true,"direct":false,"answer":345}],
  ["test/language/eval-code/indirect/var-env-func-init-global-update-non-configurable.js",{"sha256":"6e916b55962048ce784af650fcb16f1a78e8bab61689ea805f20bf37254f3edc","kind":"fixed","profile":"evalGlobal","dynamic":true,"direct":false,"answer":2222}],
  ["test/language/eval-code/indirect/var-env-var-init-global-exstng.js",{"sha256":"9a001f113d4436a9e4675e6a85cef04edece5de45289251abbe184ba1255de18","kind":"oldX","profile":"evalGlobal","dynamic":true,"direct":false,"answer":45}],
  ["test/language/eval-code/indirect/var-env-var-init-global-new.js",{"sha256":"3a5ce18fff52bb66c638ab27e2c11e0c49abebe60b0ca9ba1faa9a089c91fc63","kind":"newX","profile":"evalGlobal","dynamic":true,"direct":false,"answer":9}],
  ["test/language/eval-code/direct/var-env-func-init-multi.js",{"sha256":"5790d89b7bfd7f677bc8fabec2b43a47263da1a107663b47f324b7a9665caabf","kind":"last","profile":"evalGlobalMultiSloppy","dynamic":true,"direct":true}],
  ["test/language/eval-code/indirect/var-env-func-init-multi.js",{"sha256":"ed094932817614d5d0ea7bd5394ae8a1d9755e68a0d434fa65e3caed56651aa8","kind":"last","profile":"evalGlobalMulti","dynamic":true,"direct":false}],
]);


const property = pinned(cases,new Map([
  ["evalGlobal",{flags:[],modes:["sloppy","strict"],includes:["propertyHelper.js"]}],
  ["evalGlobalSloppy",{flags:["noStrict"],modes:["sloppy"],includes:["propertyHelper.js"]}],
]),new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]));
const multi = pinned(cases,new Map([
  ["evalGlobalMulti",{flags:[],modes:["sloppy","strict"]}],
  ["evalGlobalMultiSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]));
export function verifyEval(row,profile,harness) {
  return property.verifyEval(row,profile,harness) || multi.verifyEval(row,profile,harness);
}

const descriptorCheck = [
  "object","object","The desc argument should be an object or undefined, [object Object]"
];
function inspect(ctx,path,{kind,answer},extra) {
  const evaluation = ctx.eval, global = ctx.globalThis;
  const Obj = ctx.Object, objProto = Obj.prototype, fnProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const last = kind === "last";
  const func = last || ["newFn","config","fixed"].includes(kind);
  const key = func ? "f" : "x";
  const declared = kind === "config" || kind === "fixed";
  const configurable = kind !== "fixed" && kind !== "oldX";
  const prior = kind === "oldX" ? 23 : undefined;
  const verified = sameChecks(ctx,path,last ? [
    ["second","second","initial value"],
    ["second","second","value following declaration evaluation"]
  ] : func ? [descriptorCheck,["function","function"],[answer,answer]]
           : [descriptorCheck,[prior,prior]]);
  for (const n of ["initial","x","f"]) assert.equal(n in global,false,path);
  let calls = 0, checks = 0, before = 0, saved;
  const inspectInitial = () => {
    if (func) ordinary(path,global.initial,fnProto,objProto);
    expectData(path,global,"initial",func ? saved : prior,true,true,false);
  };
  const binding = () => expectData(path,global,key,func ? saved : answer,true,true,configurable);
  const after = () => {
    inspectInitial();
    if (last || !configurable) binding();
    else assert.equal(key in global,false,path);
  };
  if (declared) {
    Obj.defineProperty = new Proxy(Obj.defineProperty,{apply(fn,self,args) {
      assert.equal(before++,0,path);
      assert.equal(self,Obj,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],global,path);
      assert.equal(args[1],"f",path);
      assert.equal("f" in global,false,path);
      expectData(path,global,"initial",configurable ? null : undefined,true,true,false);
      const attrs = args[2];
      assert.equal(Object.getPrototypeOf(attrs),objProto,path);
      assert.deepEqual([...Reflect.ownKeys(attrs)],["enumerable","writable","configurable"],path);
      expectData(path,attrs,"enumerable",!configurable,true,true,true);
      expectData(path,attrs,"writable",!configurable,true,true,true);
      expectData(path,attrs,"configurable",configurable,true,true,true);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,global,path);
      expectData(path,global,"f",undefined,!configurable,!configurable,configurable);
      return result;
    }});
  }
  if (extra) {
    ctx.eval = new Proxy(evaluation,{apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(self,undefined,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      const result = Reflect.apply(fn,self,args);
      saved = global.initial;
      inspectInitial();
      binding();
      assert.equal(result,saved,path);
      return result;
    }});
  }
  if (!last) {
    ctx.verifyProperty = new Proxy(ctx.verifyProperty,{apply(fn,self,args) {
      assert.equal(checks++,0,path);
      assert.equal(before,Number(declared),path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],global,path);
      assert.equal(args[1],key,path);
      if (!extra) saved = global.initial;
      inspectInitial();
      binding();
      const attrs = args[2];
      assert.equal(Object.getPrototypeOf(attrs),objProto,path);
      const keys = ["writable","enumerable","configurable"];
      if (!func) keys.unshift("value");
      assert.deepEqual([...Reflect.ownKeys(attrs)],keys,path);
      if (!func) expectData(path,attrs,"value",answer,true,true,true);
      expectData(path,attrs,"writable",true,true,true,true);
      expectData(path,attrs,"enumerable",true,true,true,true);
      expectData(path,attrs,"configurable",configurable,true,true,true);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      after();
      return result;
    }});
  }
  return result => {
    clean();
    verified();
    assert.equal(result,undefined,path);
    assert.equal(calls,Number(extra),path);
    assert.equal(checks,Number(!last),path);
    assert.equal(before,Number(declared),path);
    if (!extra) assert.equal(ctx.eval,evaluation,path);
    if (last && !extra) saved = global.initial;
    after();
    assert.equal((func ? "x" : "f") in global,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const gate = spec.kind === "last" ? multi : property;
  gate.requireSource(row,spec,source);
  const done = inspect(ctx,row.path,spec,false);
  return result => {
    done(result);
    if (!spec.direct) gate.trace(row,mode,spec,source,other => inspect(other,row.path,spec,true));
  };
}
export const evalGlobal = makeObserver(select(cases,"evalGlobal"),monitor);
export const evalGlobalSloppy = makeObserver(select(cases,"evalGlobalSloppy"),monitor);
export const evalGlobalMulti = makeObserver(select(cases,"evalGlobalMulti"),monitor);
export const evalGlobalMultiSloppy = makeObserver(select(cases,"evalGlobalMultiSloppy"),monitor);
