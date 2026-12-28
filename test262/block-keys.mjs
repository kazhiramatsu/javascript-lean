import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/block-scope/syntax/for-in/acquire-properties-from-array.js",{"sha256":"2d73290d1646f6dc8c9dba1294f15b71a2924bd97fec257464b4ad39214b6908","kind":"array","probes":20}],
  ["test/language/block-scope/syntax/for-in/acquire-properties-from-object.js",{"sha256":"46c721bc84025ff8f86bae96005a2bb241155d739f556d562fb385c16da78ff8","kind":"object","probes":20}],
  ["test/language/block-scope/syntax/for-in/mixed-values-in-iteration.js",{"sha256":"0dd91d835b0108ceebe43b48bee0dd62662287d3620358dee784883bfde49a41","kind":"closures","probes":5}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const fnProto = ctx.Function.prototype;
  const arrayProto = ctx.Array.prototype;
  const names = ["fn","props","subject","array","x","p","q","k","a"];
  for (const n of names) assert.equal(n in ctx,false,path);
  const clean = noFailure(ctx,path);
  const captures = spec.kind === "closures";
  const keys = spec.kind === "array" ? ["0","1","2"] : ["x","y","zoom"];
  const calls = [];
  if (captures) {
    for (const k of ["a","b","c","d","e"]) calls.push([k,k]);
  } else {
    const inputs = spec.kind === "array"
      ? ["[]","[1]","[1, 2]","[1, 2, 3]"]
      : ["{}","{x:1}","{x:1, y:2}","{x:1, y:2, zoom:3}"];
    const ordinal = ["first","second","third","fourth"];
    for (let n=0;n<inputs.length;n++) {
      calls.push([n,n,inputs[n] + ": length"]);
      for (let i=0;i<4;i++) {
        const k = i<n ? keys[i] : undefined;
        calls.push([k,k,inputs[n] + ": " + ordinal[i] + " property"]);
      }
    }
  }
  assert.equal(calls.length,spec.probes,path);
  const compared = sameChecks(ctx,path,calls);
  return result => {
    assert.equal(result,undefined,path);
    compared();
    clean();
    const name = captures ? "fn" : "props";
    const fn = ctx[name];
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),fnProto,path);
    expectData(path,fn,"name",name,false,false,true);
    expectData(path,fn,"length",1,false,false,true);
    const globals = new Map([[name,fn]]);
    if (!captures) {
      const subject = ctx.subject;
      assert.equal(Array.isArray(subject),true,path);
      assert.equal(Object.getPrototypeOf(subject),arrayProto,path);
      expectData(path,subject,"length",3,true,false,false);
      for (let i=0;i<keys.length;i++) expectData(path,subject,String(i),keys[i],true,true,true);
      assert.equal("3" in subject,false,path);
      globals.set("subject",subject);
    }
    bindings(ctx,path,names,globals);
  };
}

export const blockKeys = makeObserver(cases,monitor);
