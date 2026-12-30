import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/String/prototype/toLocaleLowerCase/validates-all-locale-identifiers.js","4fb31d201ba0f96e36ef40708119cd799553fde75254400362469826da4d1f47"],
  ["test/intl402/String/prototype/toLocaleUpperCase/validates-all-locale-identifiers.js","e23a4578079f1d5dda32110f446952441f671ba62c6076191cf64a9d5db67631"]
]);
export const intlCaseListSite=path=>paths.has(path);
export const intlCaseListProfile=path=>paths.has(path)?"intlCaseList":undefined;
export function intlCaseListMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlCaseList",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function observeIntlCaseList(row,source,harness,mode) {
  const {path}=row;
  intlCaseListMetadata(row,"intlCaseList");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  const method=path.includes("/toLocaleUpperCase/")?"toLocaleUpperCase":"toLocaleLowerCase";
  const requested=["en-US","this is not a valid locale"];
  function run() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function requireFailure(ctx) {
    const message="Expected a RangeError to be thrown but no exception was thrown at all";
    assert.throws(()=>script.runInContext(ctx,{timeout:2000}),
      err=>Object.getPrototypeOf(err)===ctx.Test262Error.prototype && err.message===message,path);
    assert.deepEqual(Array.from(ctx.locales),requested,path);
    assert.throws(()=>ctx.Intl.getCanonicalLocales(ctx.locales),ctx.RangeError,path);
  }
  // Keep the original assertion intact. Independently observe that the
  // callback actually returns the empty string with the same locale list.
  requireFailure(run());
  const ctx=run(), undo=[];
  let entered=0, returned=0;
  try {
    hookNumberUnit(undo,ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(++entered,1,path);
      return Reflect.apply(fn,self,args);
    }},path);
    hookNumberUnit(undo,ctx.String.prototype,method,{apply(fn,self,args) {
      assert.equal(entered,1,path);
      assert.equal(self,"",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.locales,path);
      assert.deepEqual(Array.from(args[0]),requested,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,"",path);
      returned++;
      return result;
    }},path);
    requireFailure(ctx);
    assert.equal(returned,1,path);
    return returned;
  } finally {
    for(const restore of undo) restore();
  }
}

// Exercise a late invalid locale without a Test262 assertion. The proxy
// here is only for diagnosing the host's reads in this separate control.
export function localeListSample() {
  const values = [];
  for (const method of ["toLocaleLowerCase","toLocaleUpperCase"]) {
    for (const input of ["","I"]) {
      const reads = [];
      const list = new Proxy(["en-US","bad tag"],{
        get(o,k,r) { reads.push("get "+k); return Reflect.get(o,k,r); },
        has(o,k) { reads.push("has "+k); return Reflect.has(o,k); }
      });
      let result;
      try { result = String.prototype[method].call(input,list); }
      catch (ex) { assert.equal(ex.constructor,RangeError); result = "RangeError"; }
      assert.throws(()=>Intl.getCanonicalLocales(["en-US","bad tag"]),RangeError);
      values.push({method,input,result,reads});
    }
  }
  return values;
}
