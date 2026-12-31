import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pinned = "test/intl402/Locale/prototype/getNumberingSystems/selected-outputs.js";
const digest = "bb0d84ef437c47f4a08e1079869df016ca430e401881f51f31d5984b8494b96a";
export const intlLocaleNumeralsDifferenceSite = path => path === pinned;

export function intlLocaleNumeralsDifferenceMetadata(row, profile) {
  const { path } = row;
  assert.equal(profile, "intlLocaleNumeralsDifference", path);
  assert.ok(intlLocaleNumeralsDifferenceSite(path), path);
  assert.equal(row.sha256, digest, path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale","Intl.Locale-info"],["compareArray.js"],
      ["assert.js","sta.js","compareArray.js"],["sloppy","strict"]],path);
}

export function intlLocaleNumeralsDifferenceMessage(path) {
  assert.ok(intlLocaleNumeralsDifferenceSite(path), path);
  return "'ar' has numbering system 'arab'";
}

function failed(ctx, script, path, origin) {
  const msg = intlLocaleNumeralsDifferenceMessage(path);
  assert.throws(() => script.runInContext(ctx, { timeout:2400 }), e =>
    Object.getPrototypeOf(e) === ctx.Test262Error.prototype && e.message === msg &&
    (!origin || origin() === e), path);
}

function dense(ctx, value, first, path) {
  assert.equal(Array.isArray(value), true, path);
  assert.equal(Object.getPrototypeOf(value), ctx.Array.prototype, path);
  assert.deepEqual(Reflect.ownKeys(value), ["0","length"], path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(value, "0"),
    { value:first, writable:true, enumerable:true, configurable:true }, path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(value, "length"),
    { value:1, writable:true, enumerable:false, configurable:false }, path);
}

function preflight(ctx, path) {
  // Verify only the matched tags and the published ECMA-402 branch.
  // The availability of data *in common use* is a distinct draft premise.
  for (const [tag,first] of [["en","latn"],["ar","latn"],["ar-SA","arab"],["hi","latn"]]) {
    const { Locale, NumberFormat } = ctx.Intl;
    assert.deepEqual(Array.from(NumberFormat.supportedLocalesOf(tag,{localeMatcher:"lookup"})), [tag], path);
    const l = new Locale(tag);
    assert.equal(l.toString(), tag, path);
    assert.equal(l.numberingSystem, undefined, path);
    assert.equal(new NumberFormat(tag).resolvedOptions().numberingSystem, first, path);
    dense(ctx, l.getNumberingSystems(), first, path);
  }
}

function traced(ctx, script, path) {
  const undo = [], proto = ctx.Intl.Locale.prototype;
  const hook = (o,k,h) => hookNumberUnit(undo,o,k,h,path);
  const plan = ["en","get","array","ar","get","same","index","fail"];
  const event = tag => assert.equal(plan.shift(), tag, path);
  let loc, result, error, count = 0;
  try {
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      assert.equal(args.length,1,path);
      event(args[0]);
      loc = Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(loc),proto,path);
      return loc;
    }});
    hook(proto,"getNumberingSystems",{apply(fn,self,args) {
      event("get");
      assert.equal(args.length,0,path);
      assert.equal(self,loc,path);
      const xs = Reflect.apply(fn,self,args);
      dense(ctx,xs,"latn",path);
      assert.notEqual(xs,result,path);
      result = xs;
      // Use an own reference on this result only, after checking its shape.
      // Other calls in the harness and any other arrays are left untouched.
      if (count===1) {
        const indexOf = xs.indexOf;
        Object.defineProperty(xs,"indexOf",{configurable:true,value:new Proxy(indexOf,{
          apply(lookup,that,params) {
            event("index");
            assert.equal(that,xs,path);
            assert.deepEqual(Array.from(params),["arab"],path);
            const n = Reflect.apply(lookup,that,params);
            assert.equal(n,-1,path);
            return n;
          }
        })});
      }
      return xs;
    }});
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      event("array");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],result,path);
      assert.notEqual(args[0],args[1],path);
      dense(ctx,args[1],"latn",path);
      assert.equal(args[2],"'en' locale only has 'latn' numbering",path);
      const v = Reflect.apply(fn,self,args);
      count++;
      return v;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      event("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),["latn","latn","default numbering system of 'ar' is 'latn'"],path);
      const v = Reflect.apply(fn,self,args);
      count++;
      return v;
    }});
    hook(ctx,"assert",{apply(fn,self,args) {
      event("fail");
      assert.deepEqual(Array.from(args),[false,intlLocaleNumeralsDifferenceMessage(path)],path);
      try { return Reflect.apply(fn,self,args); }
      catch (e) { error = e; throw e; }
    }});
    failed(ctx,script,path,()=>error);
    assert.equal(plan.length,0,path);
    assert.equal(count,2,path);
    return count;
  } finally {
    for (const restore of undo) restore();
  }
}

export function observeIntlLocaleNumeralsDifference(row,source,harness,mode) {
  const { path } = row;
  intlLocaleNumeralsDifferenceMetadata(row,"intlLocaleNumeralsDifference");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script = new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  failed(fresh(),script,path);
  const ctx = fresh();
  preflight(ctx,path);
  return traced(ctx,script,path);
}
