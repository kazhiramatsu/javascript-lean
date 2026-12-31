import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/NumberFormat/prototype/resolvedOptions/basic.js","5e0b9ad9d99640732f50f553385e286934a2d97c5cdb9b7dfb5518600b8f9501"]
]);

export const intlNumberResolvedSite=path=>pins.has(path);

export const intlNumberResolvedProfile=path=>pins.has(path)?"intlNumberResolved":undefined;

export function intlNumberResolvedMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlNumberResolved",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  const includes=["testIntl.js","propertyHelper.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

export function preflightIntlNumberResolved(ctx,path) {
  assert.ok(pins.has(path),path);
  const {locale,notation,numberingSystem}=new ctx.Intl.NumberFormat().resolvedOptions();
  assert.equal(notation,"standard",path);
  assert.equal(numberingSystem,"latn",path);
  assert.ok(Array.from(ctx.allNumberingSystems()).includes("latn"),path);
  assert.equal(ctx.isValidNumberingSystem(numberingSystem),true,path);
  assert.match(locale,/^(?:ab|af|de|en|ff|fr|pt|th|zu)(?:-(?:BR|CA|CD|RT|TH|US))?$/,path);
  assert.equal(ctx.isCanonicalizedStructurallyValidLanguageTag(locale),true,path);
  return locale;
}

const order=["locale","numberingSystem","style","currency","currencyDisplay","minimumIntegerDigits",
  "minimumFractionDigits","maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","useGrouping"];
const flags={writable:true,enumerable:true,configurable:true};

// Only verifyProperty sees the forwarding proxy. Both resolved-options calls
// return ordinary objects and all direct comparisons use the original identities.
export function traceIntlNumberResolved(ctx,script,path,defaultLocale) {
  const locale=preflightIntlNumberResolved(ctx,path);
  if(defaultLocale!==undefined) assert.equal(locale,defaultLocale,path);
  const data={locale,numberingSystem:"latn",style:"decimal",minimumIntegerDigits:1,
    minimumFractionDigits:0,maximumFractionDigits:3,useGrouping:"auto"};
  const undo=[],instances=[],results=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const proto=ctx.Intl.NumberFormat.prototype;
  let count=0,n=0,inside=false,saved;
  const same=Object.values(data).slice(2);
  try {
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      assert.equal(args.length,0,path);
      assert.equal(instances.length,results.length,path);
      assert.equal(target,ctx.Intl.NumberFormat,path);
      const value=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      instances.push(value);
      return value;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(self,instances[results.length],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
      for(const key of order) {
        const desc=Object.hasOwn(data,key)?{...flags,value:data[key]}:undefined;
        assert.deepEqual(Object.getOwnPropertyDescriptor(value,key),desc,path);
      }
      results.push(value);
      if(results.length===2) saved=Object.getOwnPropertyDescriptors(value);
      return value;
    }});
    function intercept(o,key,check) {
      hook(o,key,{apply(fn,self,args) {
        if(inside) return Reflect.apply(fn,self,args);
        inside=true;
        try {
          const out=check(fn,self,args);
          n++;
          return out;
        } finally {inside=false;}
      }});
    }
    intercept(ctx.assert,"notSameValue",(fn,self,args)=>{
      assert.equal(n,0,path);
      assert.equal(results.length,2,path);
      assert.notEqual(results[0],results[1],path);
      assert.notEqual(instances[0],instances[1],path);
      assert.equal(args[0],results[1],path);
      assert.equal(args[1],results[0],path);
      assert.equal(args[2],"resolvedOptions returned the same object twice.",path);
      assert.equal(args.length,3,path);
      return Reflect.apply(fn,self,args);
    });
    intercept(ctx,"isCanonicalizedStructurallyValidLanguageTag",(fn,self,args)=>{
      assert.equal(n,1,path);
      assert.deepEqual(Array.from(args),[locale],path);
      const ok=Reflect.apply(fn,self,args);
      assert.equal(ok,true,path);
      return ok;
    });
    intercept(ctx,"isValidNumberingSystem",(fn,self,args)=>{
      assert.equal(n,3,path);
      assert.deepEqual(Array.from(args),["latn"],path);
      const ok=Reflect.apply(fn,self,args);
      assert.equal(ok,true,path);
      return ok;
    });
    intercept(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.ok(n>=5&&n<10,path);
      assert.deepEqual(Array.from(args),[same[n-5],same[n-5]],path);
      return Reflect.apply(fn,self,args);
    });
    intercept(ctx,"assert",(fn,self,args)=>{
      assert.ok(n===2 || n===4,path);
      const expected=n===2?"Invalid locale: "+locale:"Invalid numbering system: latn";
      assert.deepEqual(Array.from(args),[true,expected],path);
      return Reflect.apply(fn,self,args);
    });
    intercept(ctx,"verifyProperty",(fn,self,args)=>{
      const [o,k,desc]=args;
      assert.equal(n,10+count,path);
      assert.equal(args.length,3,path);
      assert.equal(o,results[0],path);
      assert.equal(k,order[count++],path);
      const observed=[];
      const defined=Object.hasOwn(data,k),old=data[k];
      if(defined) {
        assert.equal(desc,ctx.dataPropertyDesc,path);
        assert.deepEqual({...desc},flags,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),{...flags,value:old},path);
      } else {
        assert.equal(desc,undefined,path);
        assert.equal(Object.getOwnPropertyDescriptor(o,k),undefined,path);
      }
      const observer=new Proxy(o,{
        set(t,key,v) {
          observed.push(["write",key,v]);
          return Reflect.set(t,key,v,t);
        },
        deleteProperty(t,key) {
          observed.push(["delete",key]);
          return Reflect.deleteProperty(t,key);
        }
      });
      const ok=Reflect.apply(fn,self,[observer,k,desc]);
      assert.equal(ok,true,path);
      const trial=typeof old==="number"?(old===0?1:old-1):"unlikelyValue";
      assert.deepEqual(observed,defined?[
        ["write",k,trial],["write",k,old],["delete",k]
      ]:[],path);
      assert.equal(Object.hasOwn(o,k),false,path);
      return ok;
    });
    assert.equal(script.runInContext(ctx,{timeout:2250}),true,path);
    assert.equal(n,21,path);
    assert.equal(count,11,path);
    assert.equal(instances.length,2,path);
    assert.equal(results.length,2,path);
    assert.equal(ctx.actual,results[0],path);
    assert.equal(ctx.actual2,results[1],path);
    assert.deepEqual(Object.getOwnPropertyDescriptors(results[1]),saved,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
