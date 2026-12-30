import assert from "node:assert/strict";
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
export function preflightIntlCaseList(ctx,path) {
  assert.ok(paths.has(path),path);
  assert.equal(typeof ctx.RangeError,"function",path);
  return 1;
}
export function traceIntlCaseList(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const method=path.includes("/toLocaleUpperCase/")?"toLocaleUpperCase":"toLocaleLowerCase";
  const undo=[],log=[];
  const original=["en-US","this is not a valid locale"];
  let entered=false,raised=false,done=0;
  try {
    hookNumberUnit(undo,ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(entered,false,path);
      entered=true;
      const value=Reflect.apply(fn,self,args);
      assert.equal(raised,true,path);
      done++;
      return value;
    }},path);
    hookNumberUnit(undo,ctx.String.prototype,method,{apply(fn,self,args) {
      assert.equal(entered,true,path);
      assert.equal(raised,false,path);
      assert.equal(self,"",path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.locales,path);
      assert.deepEqual(Array.from(args[0]),original,path);
      const observe=new Proxy(args[0],{
        has(o,k) {log.push("has "+k);return Reflect.has(o,k);},
        get(o,k,r) {log.push("get "+k);return Reflect.get(o,k,r);}
      });
      try {
        Reflect.apply(fn,self,[observe]);
      } catch(error) {
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        assert.deepEqual(log,["get length","has 0","get 0","has 1","get 1"],path);
        raised=true;
        throw error;
      }
      assert.fail("unexpected normal completion "+path);
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:1900}),undefined,path);
    assert.deepEqual(Array.from(ctx.locales),original,path);
    assert.equal(done,1,path);
    return done;
  } finally {
    for(const restore of undo) restore();
  }
}
