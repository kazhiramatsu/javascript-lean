import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/Segmenter/constructor/constructor/options-valid-combinations.js","63d92af42307f0324ed19931fa2e7a6087bd130688df6db8d5d070bf0caa55cc"]
]);
const settings=[undefined,"grapheme","word","sentence"];
export const intlSegmentOptionsSite=path=>files.has(path);
export const intlSegmentOptionsCount=path=>files.has(path)?settings.length:0;
export function intlSegmentOptionsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlSegmentOptions",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function traceIntlSegmentOptions(ctx,script,path) {
  assert.ok(files.has(path),path);
  const undo=[],seen=new WeakSet(), proto=ctx.Intl.Segmenter.prototype;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function fresh(o,prototype) {
    assert.equal(Object.getPrototypeOf(o),prototype,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
  }
  let index=0,instance,result;
  try {
    hook(ctx.Intl,"Segmenter",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.Segmenter,path);
      assert.equal(instance,undefined,path);
      assert.ok(index<settings.length,path);
      assert.equal(args.length,2,path);
      const [locales,input]=args;
      fresh(locales,ctx.Array.prototype);
      assert.ok(ctx.Array.isArray(locales)&&locales.length===0,path);
      fresh(input,ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(input),index===0?[]:["granularity"],path);
      if(index!==0) assert.deepEqual(Object.getOwnPropertyDescriptor(input,"granularity"),
        {value:settings[index],writable:true,enumerable:true,configurable:true},path);
      instance=Reflect.construct(fn,args,target);
      fresh(instance,proto);
      return instance;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.ok(instance,path);
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      assert.equal(result,undefined,path);
      result=Reflect.apply(fn,self,args);
      fresh(result,ctx.Object.prototype);
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,"granularity"),
        {value:settings[index]??"grapheme",writable:true,enumerable:true,configurable:true},path);
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.ok(result,path);
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[result.granularity,settings[index]??"grapheme"],path);
      instance=result=undefined;
      index++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(instance,undefined,path);
    assert.equal(index,intlSegmentOptionsCount(path),path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
