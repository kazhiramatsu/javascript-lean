import { observeZoneFailure } from "./intl-named-zone.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/timezone-case-insensitive.js","6d515b19d93696d0a118dd727feeea44ed20ad4b9367a1215ddfb7c06c966db6"]
]);
const long="America/Argentina/Buenos_Aires";
const short="America/Buenos_Aires";
const leading=[
  "Africa/Abidjan",
  "Africa/Algiers",
  "Africa/Bissau",
  "Africa/Cairo",
  "Africa/Casablanca",
  "Africa/Ceuta",
  "Africa/El_Aaiun",
  "Africa/Johannesburg",
  "Africa/Juba",
  "Africa/Khartoum",
  "Africa/Lagos",
  "Africa/Maputo",
  "Africa/Monrovia",
  "Africa/Nairobi",
  "Africa/Ndjamena",
  "Africa/Sao_Tome",
  "Africa/Tripoli",
  "Africa/Tunis",
  "Africa/Windhoek",
  "America/Adak",
  "America/Anchorage",
  "America/Araguaina",
  long
];

export const intlZoneCaseSite=path=>files.has(path);
export function intlZoneCaseMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlZoneCase",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["canonical-tz"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlZoneCaseMessage='Time zone created from string "America/Argentina/Buenos_Aires" Expected SameValue(«"America/Buenos_Aires"», «"America/Argentina/Buenos_Aires"») to be true';

function failure(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:3500}),e=>{
    assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
    assert.equal(e.constructor,ctx.Test262Error,path);
    assert.equal(e.message,intlZoneCaseMessage,path);
    if(origin) assert.equal(e,origin(),path);
    return true;
  },path);
}

export function observeIntlZoneCase(row,script,fresh) {
  const {path}=row;
  intlZoneCaseMetadata(row,"intlZoneCase");
  const untouched=fresh();
  failure(untouched,script,path);
  const ctx=fresh(),undo=[],DF=ctx.Intl.DateTimeFormat;
  assert.notEqual(ctx,untouched,path);
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  const options=new Set(),objects=new Set(),records=new Set();
  let phase="catalogue",index=0,checked=0,origin,keys,formatter,catalogue;
  const id=()=>leading[index];
  const input=()=>[id(),id().toUpperCase(),id().toLowerCase()][checked%3];
  const answer=()=>id()===long?short:id();
  function step(before,after) {
    assert.equal(phase,before,path);
    phase=after;
  }
  try {
    hook(ctx.Intl,"supportedValuesOf",{apply(fn,self,args) {
      step("catalogue","generate");
      assert.equal(self,ctx.Intl,path);
      assert.deepEqual(Array.from(args),["timeZone"],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
      catalogue=Array.from(result);
      assert.equal(catalogue.length,418,path);
      assert.deepEqual(catalogue,[...new Set(catalogue)].sort(),path);
      for(const zone of leading) assert.equal(catalogue.includes(zone),zone!==long,path);
      assert.ok(catalogue.includes(short),path);
      step("generate","union");
      return result;
    }});
    hook(ctx,"Set",{construct(fn,args,target) {
      step("union","make");
      assert.equal(target,ctx.Set,path);
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      const combined=Array.from(args[0]);
      assert.equal(combined.length,595+catalogue.length,path);
      assert.deepEqual(combined.slice(595),catalogue,path);
      assert.deepEqual(combined.slice(0,leading.length),leading,path);
      assert.ok(combined.every(k=>typeof k==="string"),path);
      const set=Reflect.construct(fn,args,target);
      keys=Array.from(set);
      assert.deepEqual(keys,[...new Set(combined)],path);
      assert.deepEqual(keys.slice(0,leading.length),leading,path);
      step("make","lower");
      return set;
    }});
    for(const [method,here,next] of [["toLowerCase","lower","upper"],["toUpperCase","upper","ctor"]]) {
      hook(ctx.String.prototype,method,{apply(fn,self,args) {
        step(here,"case");
        assert.equal(args.length,0,path);
        assert.equal(self,keys[index],path);
        assert.equal(self,id(),path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,id()[method](),path);
        step("case",next);
        return value;
      }});
    }
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("ctor","enter");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.ok(!options.has(args[1]),path);
      options.add(args[1]);
      const bag=checkedDateOptions(ctx,path,args[1],{timeZone:input()});
      formatter=Reflect.construct(fn,[args[0],bag.proxy],target);
      bag.at(dateOptionKeys.length);
      assert.equal(Object.getPrototypeOf(formatter),DF.prototype,path);
      assert.ok(!objects.has(formatter),path);
      objects.add(formatter);
      step("enter","resolve");
      return formatter;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      step("resolve","read");
      assert.equal(self,formatter,path);
      assert.equal(args.length,0,path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
      assert.ok(!records.has(out),path);
      records.add(out);
      assert.deepEqual(Object.getOwnPropertyDescriptor(out,"timeZone"),
        {value:answer(),writable:true,enumerable:true,configurable:true},path);
      return new Proxy(out,{get(o,k,r) {
        step("read","assert");
        assert.equal(k,"timeZone",path);
        return Reflect.get(o,k,r);
      }});
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      step("assert","compare");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[answer(),id(),'Time zone created from string "'+input()+'"'],path);
      try {
        const out=Reflect.apply(fn,self,args);
        checked++;
        if(checked%3===0) index++;
        step("compare",checked%3===0?"lower":"ctor");
        return out;
      } catch(e) {
        assert.equal(checked,66,path);
        origin=e;
        step("compare","failed");
        throw e;
      }
    }});
    failure(ctx,script,path,()=>origin);
    assert.deepEqual([phase,index,checked,options.size,objects.size,records.size],
      ["failed",22,66,67,67,67],path);
    return 1;
  } finally {
    for(const f of undo) f();
  }
}

export function checkIntlZoneCase(row,source,harness) {
  return observeZoneFailure(row,source,harness,observeIntlZoneCase);
}
