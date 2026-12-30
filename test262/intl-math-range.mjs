import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/NumberFormat/prototype/formatRange/x-greater-than-y-not-throws.js","dfef2d1112b6f9fedb90c3005feac5e003728f294103b810aec7e243f51fa9a9"],
  ["test/intl402/NumberFormat/prototype/formatRangeToParts/x-greater-than-y-not-throws.js","f90ddf281947176c9e280154dafa5ab07f6fb8a5f0ac85e3edb9d7281b5191d1"],
  ["test/intl402/PluralRules/prototype/selectRange/x-greater-than-y-not-throws.js","a8b700b34918532aee4f214710fe792437ac544fbdc2c9263588000db7dcd52d"]
]);
export const intlMathRangeSite=path=>files.has(path);
export function intlMathRangeMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlMathRange",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
const pairs=[[23,12],[23n,12n],[23,-Infinity],[23,-0],[0,-0],
  [Infinity,23],[Infinity,-Infinity],[Infinity,-0],[-0,-1],[-0,-Infinity]];
const plural=[[201,102]];
const family=path=>path.split("/").at(-4);
const method=path=>path.split("/").at(-2);
const plan=path=>family(path)==="PluralRules"?plural:pairs;
export const intlMathRangeCount=path=>plan(path).length;

export function preflightIntlMathRange(ctx,path) {
  assert.ok(files.has(path),path);
  const service=ctx.Intl[family(path)];
  assert.equal(typeof service,"function",path);
  assert.equal(typeof service.prototype[method(path)],"function",path);
  const locale=new service().resolvedOptions().locale;
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  return intlMathRangeCount(path);
}

export function traceIntlMathRange(ctx,script,path) {
  const count=preflightIntlMathRange(ctx,path);
  const name=family(path),call=method(path),rows=plan(path);
  const Service=ctx.Intl[name],parts=call==="formatRangeToParts",select=call==="selectRange";
  const type=parts?"object":"string";
  const message=select?"should not throw RangeError":"should return "+type+" not throw RangeError";
  const undo=[],objects=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let receiver,returned,checked=0;
  try {
    hook(ctx.Intl,name,{construct(fn,args,target) {
      assert.equal(receiver,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl[name],path);
      receiver=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(receiver),Service.prototype,path);
      return receiver;
    }});
    hook(Service.prototype,call,{apply(fn,self,args) {
      assert.ok(receiver&&checked<count,path);
      assert.equal(self,receiver,path);
      assert.equal(returned,undefined,path);
      assert.equal(args.length,2,path);
      for(let i=0;i<2;i++) assert.ok(Object.is(args[i],rows[checked][i]),path+" argument "+i);
      const result=Reflect.apply(fn,self,args);
      returned=typeof result;
      assert.equal(returned,type,path);
      if(select) assert.ok(["zero","one","two","few","many","other"].includes(result),path);
      if(parts) {
        assert.ok(Array.isArray(result)&&!objects.has(result)&&result.length>0,path);
        assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
        objects.add(result);
        for(let i=0;i<result.length;i++) {
          const row=result[i];
          assert.equal(Object.getPrototypeOf(row),ctx.Object.prototype,path);
          assert.ok(!objects.has(row),path);
          objects.add(row);
          assert.equal(typeof row.type,"string",path);
          assert.equal(typeof row.value,"string",path);
          assert.ok(["shared","startRange","endRange"].includes(row.source),path);
        }
      }
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(returned,type,path);
      assert.deepEqual(Array.from(args),[returned,type,message],path);
      returned=undefined;
      checked++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(checked,count,path);
    assert.equal(returned,undefined,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
