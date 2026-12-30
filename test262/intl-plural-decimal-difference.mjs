import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [site,pin]=
  ["test/intl402/PluralRules/prototype/select/string-rounding-mode.js","0e7e5e52f082292e39852c707a823d6bb7dc465c3d1cf2b2597084842c6b5821"];
const decimal="1.0000000000000001";
const labels=[decimal+" as a Number rounds down to 1",decimal+" as a String rounds up to 2"];
export const intlPluralDecimalDifferenceMessage=labels[1]+' Expected SameValue(«"one"», «"other"») to be true';
export const intlPluralDecimalDifferenceSite=path=>path===site;

export function intlPluralDecimalDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.equal(path,site);
  assert.equal(profile,"intlPluralDecimalDifference",path);
  assert.equal(row.sha256,pin,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// Check the exact Test262Error on unmodified source and then again with
// observed calls. Only the first group can run under the old conversion.
export function observeIntlPluralDecimalDifference(row,source,harness,mode) {
  const {path}=row;
  intlPluralDecimalDifferenceMetadata(row,"intlPluralDecimalDifference");
  assert.equal(sha256(source),pin,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function failure(ctx,origin) {
    assert.throws(()=>script.runInContext(ctx,{timeout:2100}),
      e=>Object.getPrototypeOf(e)===ctx.Test262Error.prototype &&
        e.message===intlPluralDecimalDifferenceMessage && (!origin||e===origin()),path);
  }
  failure(fresh());
  const ctx=fresh(), undo=[], expected=[1,1,decimal,2], results=["one","one","one","other"];
  const ctor=ctx.Intl.PluralRules;
  let receiver, failed, seen=0, checked=0;
  try {
    hookNumberUnit(undo,ctx.Intl,"PluralRules",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.PluralRules,path);
      assert.equal(receiver,undefined,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      const bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),["roundingMode","maximumFractionDigits"],path);
      assert.equal(bag.roundingMode,"ceil",path);
      assert.equal(bag.maximumFractionDigits,0,path);
      receiver=Reflect.construct(fn,args,fn);
      const info=receiver.resolvedOptions();
      assert.equal(info.locale,"en",path);
      assert.equal(info.type,"cardinal",path);
      assert.equal(info.roundingMode,"ceil",path);
      assert.equal(info.maximumFractionDigits,0,path);
      return receiver;
    }},path);
    hookNumberUnit(undo,ctor.prototype,"select",{apply(fn,self,args) {
      assert.ok(receiver,path);
      assert.equal(self,receiver,path);
      assert.equal(args.length,1,path);
      assert.ok(seen<expected.length,path);
      assert.equal(checked,Math.floor(seen/2),path);
      assert.equal(args[0],expected[seen],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,results[seen++],path);
      return result;
    }},path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(seen,2*(checked+1),path);
      assert.deepEqual(Array.from(args),[results[seen-2],results[seen-1],labels[checked]],path);
      try {
        const result=Reflect.apply(fn,self,args);
        checked++;
        return result;
      } catch(e) {
        failed=e;
        throw e;
      }
    }},path);
    failure(ctx,()=>failed);
    assert.equal(seen,4,path);
    assert.equal(checked,1,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
