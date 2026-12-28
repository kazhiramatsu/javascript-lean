import { Script } from "node:vm";
import { orderedChecks } from "./try-catch.mjs";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/12.14-13.js",{"sha256":"6d5e63a17411d547232c6341ee67122bbe6e205034c3948f862890e16f1eab9c","kind":"local","key":"x_12_14_13"}],
  ["test/language/statements/try/12.14-14.js",{"sha256":"672b5478a7848e49ebeec55d698a1181b6cc0919f4854d9c036a3268a3acd9bd","kind":"direct","key":"_12_14_14_foo"}],
  ["test/language/statements/try/12.14-15.js",{"sha256":"ec67c0825c4e74f89bc975749919e5ac7617352885bef0d362a2f7790f5326cb","kind":"method","key":"_12_14_15_foo"}],
  ["test/language/statements/try/12.14-16.js",{"sha256":"278851929acdeec9860584cb0f9f9ec9450cde196043e66de96761605916f2c2","kind":"replace","key":"_12_14_16_foo"}],
]);


export const observer=makeObserver(cases,(ctx,row,mode,spec)=>{
  const { path }=row,{ kind,key }=spec;
  assert.equal(mode,"sloppy",path);
  const local=kind==="local",want=local?"instance":kind==="replace"?"test1":"test";
  const names=["e","obj","foo","result","global","res1","res2","res3"];
  for(const name of [...names,key]) assert.equal(name in ctx,false,path);
  const checks=local
    ? [1,2,3].map(i=>["assert",true,"res"+i+" !== true"])
    : [["same",want,want,"result"]];
  const checked=orderedChecks(ctx,path,checks),passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    checked();
    passed();
    const d=Object.getOwnPropertyDescriptor(ctx,key);
    assert.ok(d && d.writable && d.enumerable && d.configurable,path);
    assert.equal(d.value,want,path);
    const bound=new Map();
    if(local) {
      for(const name of ["res1","res2","res3"]) bound.set(name,true);
    } else {
      assert.equal(new Script("global===globalThis").runInContext(ctx,{timeout:1000}),true,path);
      bound.set("global",ctx.global);
      bound.set("result",want);
    }
    bindings(ctx,path,names,bound);
  };
});
