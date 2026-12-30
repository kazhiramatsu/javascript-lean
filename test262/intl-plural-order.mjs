import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [numeric,plural]=[
  ["test/intl402/NumberFormat/prototype/resolvedOptions/return-keys-order-default.js","883874755a2a4e7a80eb4f9411837dec55477ba4bbeac06a9ada3e3f72e33749"],
  ["test/intl402/PluralRules/prototype/resolvedOptions/return-keys-order-default.js","531c950de67484f08f787390811f2c19bd796e668892bc66b04ed21707ea4f09"]
];
const pins=new Map([numeric,plural]);
export const intlPluralOrderSite=path=>pins.has(path);
export const intlPluralOrderCount=path=>path===numeric[0]?2:path===plural[0]?3:0;
export function intlPluralOrderMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlPluralOrder",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],["compareArray.js"],
      ["assert.js","sta.js","compareArray.js"],["sloppy","strict"]],path);
}

const magnitude=["minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
  "minimumSignificantDigits","maximumSignificantDigits"];
const rounding=["roundingIncrement","roundingMode","roundingPriority","trailingZeroDisplay"];
const numFields=["locale","numberingSystem","style","currency","currencyDisplay","currencySign",
  "unit","unitDisplay",...magnitude,"useGrouping","notation","compactDisplay","signDisplay",...rounding];
const pluralFields=["locale","type","notation",...magnitude,"pluralCategories",...rounding];
const extensions=[{style:"currency",currency:"XTS"},{style:"unit",unit:"percent"}];
const settings=[{},{minimumSignificantDigits:3},{minimumFractionDigits:3}];

function literal(ctx,x,fields,path) {
  assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(x),Object.keys(fields),path);
  for(const [key,value] of Object.entries(fields))
    assert.deepEqual(Object.getOwnPropertyDescriptor(x,key),
      {value,writable:true,enumerable:true,configurable:true},path);
}

// The unmodified Script and a second realm are run separately by check.mjs.
// This observer changes only the selected native call sites and one result.
// No array prototype operation is wrapped.
export function traceIntlPluralOrder(ctx,script,path) {
  assert.ok(pins.has(path),path);
  const number=path===numeric[0], service=number?"NumberFormat":"PluralRules";
  const fields=number?numFields:pluralFields;
  const count=intlPluralOrderCount(path),proto=ctx.Intl[service].prototype;
  const undo=[],holders=new Set(),results=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const first=number?"assign":"construct";
  let phase=first,i=0,options,nf,object,actual,expected,k=0,modern,basis,bags;
  const bag=()=>number?{notation:"compact",...extensions[i]}:settings[i];
  const step=(old,next)=>{assert.equal(phase,old,path);phase=next;};
  try {
    if(number) hook(ctx.Object,"assign",{apply(fn,self,args) {
      step("assign","construct");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      const [target,base,extra]=args;
      literal(ctx,target,{},path);
      literal(ctx,base,{notation:"compact"},path);
      literal(ctx,extra,extensions[i],path);
      basis??=base;
      assert.equal(base,basis,path);
      options=Reflect.apply(fn,self,args);
      assert.equal(options,target,path);
      literal(ctx,base,{notation:"compact"},path);
      literal(ctx,extra,extensions[i],path);
      return options;
    }});
    hook(ctx.Intl,service,{construct(fn,args,target) {
      step("construct","method");
      assert.ok(i<count,path);
      assert.equal(target,ctx.Intl[service],path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      if(number) assert.equal(args[1],options,path);
      else options=args[1];
      literal(ctx,options,bag(),path);
      nf=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(nf),proto,path);
      holders.add(nf);
      return nf;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      step("method","reflect");
      assert.equal(self,nf,path);
      assert.equal(args.length,0,path);
      const reply=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(reply),ctx.Object.prototype,path);
      results.add(reply);
      if(!number) {
        modern??=Object.hasOwn(reply,"notation");
        assert.equal(Object.hasOwn(reply,"notation"),modern,path);
        if(modern) assert.equal(reply.notation,"standard",path);
      } else {
        assert.equal(reply.notation,"compact",path);
        assert.equal(reply.style,extensions[i].style,path);
      }
      expected=fields.filter(key=>{
        if(number) {
          if(key.startsWith("currency")) return i===0;
          if(key.startsWith("unit")) return i===1;
        } else {
          if(key==="notation") return modern;
          if(key.endsWith("FractionDigits")) return i!==1;
          if(key.endsWith("SignificantDigits")) return i===1;
        }
        return true;
      });
      for(const field of expected) {
        const d=Object.getOwnPropertyDescriptor(reply,field);
        assert.ok(d?.writable&&d.enumerable&&d.configurable&&d.value!==undefined,path);
      }
      object=new Proxy(reply,{has(target,key) {
        assert.equal(phase,"filter",path);
        assert.equal(key,fields[k++],path);
        const yes=Reflect.has(target,key);
        assert.equal(yes,expected.includes(key),path);
        assert.equal(yes,Object.hasOwn(target,key),path);
        if(k===fields.length) phase="json";
        return yes;
      }});
      return object;
    }});
    hook(ctx.Reflect,"ownKeys",{apply(fn,self,args) {
      step("reflect","filter");
      assert.equal(self,ctx.Reflect,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],object,path);
      actual=Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(actual),expected,path);
      k=0;
      return actual;
    }});
    hook(ctx.JSON,"stringify",{apply(fn,self,args) {
      step("json","assert");
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      if(number) assert.equal(args[0],options,path);
      else {
        bags??=args[0];
        assert.equal(args[0],bags,path);
        assert.ok(Array.isArray(bags),path);
        assert.equal(bags[i],options,path);
      }
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,JSON.stringify(number?bag():settings),path);
      return value;
    }});
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      step("assert",first);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],actual,path);
      assert.notEqual(args[1],actual,path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),expected,path);
      assert.equal(args[2],"resolvedOptions() property key order with options "+
        JSON.stringify(number?bag():settings),path);
      const ret=Reflect.apply(fn,self,args);
      i++;
      return ret;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2200}),undefined,path);
    assert.equal(i,count,path);
    assert.equal(holders.size,count,path);
    assert.equal(results.size,count,path);
    assert.equal(phase,first,path);
    return i;
  } finally {
    for(const restore of undo) restore();
  }
}
