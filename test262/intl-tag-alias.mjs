import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const files=new Map([
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-calendar.js",{
    family:"ca",profile:"intlTagAlias",
    sha256:"47b02be31cd7e24254b845bb26bc7676141cb2bf980192731bdc40519480d1ac"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-col-strength.js",{
    family:"ks",profile:"intlTagAlias",
    sha256:"193286a893142b21413f5bc1cfabcd5a111270c1d4575104f433467feab176e9"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-measurement-system.js",{
    family:"ms",profile:"intlTagAlias",
    sha256:"b595795285b31ed4fcef37aad72a03b9fe3777b7b887818e5187f7130cfb716e"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-region.js",{
    family:"rg",profile:"intlTagAliasRegion",
    sha256:"03e2b7f538476891d5e9ab0865a9d7f5f803c6aeb38098dd0e325357d1f0c7ea"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-subdivision.js",{
    family:"sd",profile:"intlTagAliasRegion",
    sha256:"bd2cb56f05d27c301397ddcdde948f064812e0242185d73b23425f284f831bd5"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-timezone.js",{
    family:"tz",profile:"intlTagAliasZone",
    sha256:"c2567495cf846b57c6628ec098ff74fd80054e1b471ee375c21da83a5cec681c"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-canonicalize-yes-to-true.js",{
    family:"yes",profile:"intlTagAliasYes",
    sha256:"1eb41a2cd01b1a3779c65d946ab2f6efe352abafa4331e585e8c80a07bfbc696"
  }],
  ["test/intl402/Intl/getCanonicalLocales/unicode-ext-key-with-digit.js",{
    family:"digit",profile:"intlTagAlias",
    sha256:"48ed9017c47ba1b99cab845c4f799474914310eeb885e31ef6edcc047ad5835e"
  }]
]);

const subdivisions=[["no23","no50"],["cn11","cnbj"],["cz10a","cz110"],["fra","frges"],
  ["frg","frges"],["lud","lucl"]];
const records={
  ca:[["ethiopic-amete-alem","ethioaa"],["islamicc","islamic-civil"]],
  ks:[["primary","level1"],["tertiary","level3"]],
  ms:[["imperial","uksystem"]],
  rg:subdivisions,sd:subdivisions,
  tz:[["cnckg","cnsha"],["eire","iedub"],["est","papty"],["gmt0","gmt"],["uct","utc"],["zulu","utc"]]
};
function inputs(key) {
  if(key==="digit") return [
    {input:"en-u-c0",invalid:true},{input:"en-u-00",invalid:true},
    {input:"en-u-0c",expected:"en-u-0c"}
  ];
  if(key==="yes") return ["kb","kc","kh","kk","kn","ka","kf","kr","ks","kv"].map((name,n)=>{
    const base="und-u-"+name,input=base+"-yes";
    return {input,expected:n<5?base:input};
  });
  return records[key].map(([alias,name])=>{
    const region=key==="sd"?name.slice(0,2).toUpperCase():"";
    const stem="und"+(region?"-"+region:"")+"-u-"+key+"-";
    return {input:stem+alias,expected:stem+name,region,name};
  });
}

export const intlTagAliasSite=path=>files.has(path);
export const intlTagAliasProfile=path=>files.get(path)?.profile;

export function intlTagAliasMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,entry.profile,path);
  assert.equal(entry.sha256,row.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlTagAlias(ctx,path) {
  const {family}=files.get(path),cases=inputs(family);
  assert.equal(typeof ctx.isCanonicalizedStructurallyValidLanguageTag,"function",path);
  assert.equal(typeof ctx.Intl.getCanonicalLocales,"function",path);
  // The LUD record lists five subdivisions. Keep its first replacement as
  // an explicit data condition. EST uses current CLDR rather than the
  // historical testIntl.js alias, which only affects a Boolean check.
  const probe=family==="sd"||family==="rg"?cases.at(-1):family==="tz"?cases[2]:undefined;
  if(probe) assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(probe.input)),[probe.expected],path);
  return cases.length;
}

// The original file always runs in its own realm. This second pass records
// service calls and assertions separately from the pinned helper's Boolean.
function observe(ctx,script,path,difference) {
  const {family}=files.get(path),cases=inputs(family),fresh=new Set(),undo=[];
  let i=0,step="entries",failed;
  const row=()=>cases[i];
  const begin=()=>family==="sd"?"substring":row().input===row().expected?"positive":"negative";
  function next() { i++; step=i===cases.length?"done":begin(); }
  if(!records[family]) step=begin();
  function patch(o,key,action) {
    const d=Object.getOwnPropertyDescriptor(o,key);
    Object.defineProperty(o,key,{...d,value:new Proxy(d.value,{apply:action})});
    undo.unshift(()=>Object.defineProperty(o,key,d));
  }
  function made(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!fresh.has(obj),path);
    fresh.add(obj);
  }
  function array(arr,n) {
    made(arr,ctx.Array.prototype);
    assert.ok(Array.isArray(arr),path);
    assert.deepEqual(Reflect.ownKeys(arr),[...Array.from({length:n},(_,k)=>String(k)),"length"],path);
  }
  try {
    if(records[family]) patch(ctx.Object,"entries",(fn,self,args)=>{
      assert.equal(step,"entries",path);
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      const actual=Reflect.apply(fn,self,args);
      array(actual,cases.length);
      for(const pair of actual) array(pair,2);
      assert.deepEqual(Array.from(actual,pair=>Array.from(pair)),records[family],path);
      step=begin();
      return actual;
    });
    if(family==="sd") {
      patch(ctx.String.prototype,"substring",(fn,self,args)=>{
        if(step==="inside") return Reflect.apply(fn,self,args);
        assert.equal(step,"substring",path);
        assert.equal(self,row().name,path);
        assert.deepEqual(Array.from(args),[0,2],path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,row().name.slice(0,2),path);
        step="uppercase";
        return result;
      });
      patch(ctx.String.prototype,"toUpperCase",(fn,self,args)=>{
        if(step==="inside") return Reflect.apply(fn,self,args);
        assert.equal(step,"uppercase",path);
        assert.equal(self,row().name.slice(0,2),path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,row().region,path);
        step="negative";
        return result;
      });
    }
    patch(ctx,"isCanonicalizedStructurallyValidLanguageTag",(fn,self,args)=>{
      const positive=step==="positive";
      assert.ok(positive||step==="negative",path);
      assert.deepEqual(Array.from(args),[positive?row().expected:row().input],path);
      step="inside";
      const actual=Reflect.apply(fn,self,args);
      assert.equal(actual,positive,path);
      step=positive?"confirmed":"refuted";
      return actual;
    });
    patch(ctx,"assert",(fn,self,args)=>{
      assert.equal(step,"confirmed",path);
      const label='"'+row().expected+'" is a canonical and structurally valid language tag.';
      assert.deepEqual(Array.from(args),[true,label],path);
      step="get";
      return Reflect.apply(fn,self,args);
    });
    patch(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      if(step==="refuted") {
        const phrase=row().invalid?"structurally valid":"canonical";
        const label='"'+row().input+'" isn\'t a '+phrase+" language tag.";
        assert.deepEqual(Array.from(args),[false,false,label],path);
        step=row().invalid?"expects":"positive";
      } else if(step==="length") {
        assert.deepEqual(Array.from(args),[1,1],path);
        step="item";
      } else {
        assert.equal(step,"item",path);
        if(difference && i===5) {
          assert.deepEqual(Array.from(args),["und-u-ka","und-u-ka-yes"],path);
          try { return Reflect.apply(fn,self,args); }
          catch(e) {failed=e;step="difference";throw e;}
        }
        assert.deepEqual(Array.from(args),[row().expected,row().expected],path);
        next();
      }
      return Reflect.apply(fn,self,args);
    });
    patch(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      assert.equal(step,"expects",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      step="get";
      const result=Reflect.apply(fn,self,args);
      assert.equal(step,"caught",path);
      next();
      return result;
    });
    patch(ctx.Intl,"getCanonicalLocales",(fn,self,args)=>{
      assert.equal(step,"get",path);
      assert.equal(self,ctx.Intl,path);
      assert.deepEqual(Array.from(args),[row().input],path);
      if(row().invalid) {
        try { Reflect.apply(fn,self,args); }
        catch(e) {
          made(e,ctx.RangeError.prototype);
          assert.equal(e.constructor,ctx.RangeError,path);
          step="caught";
          throw e;
        }
        assert.fail(path);
      }
      const actual=Reflect.apply(fn,self,args);
      array(actual,1);
      const expected=difference&&i===5?"und-u-ka":row().expected;
      assert.deepEqual(Object.getOwnPropertyDescriptor(actual,0),
        {value:expected,writable:true,enumerable:true,configurable:true},path);
      step="length";
      return actual;
    });
    if(difference) {
      checkFailure(ctx,script,path,()=>failed);
      assert.equal(step,"difference",path);
      assert.equal(i,5,path);
      return i+1;
    }
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(step,"done",path);
    assert.equal(i,cases.length,path);
    return i;
  } finally {for(const restore of undo) restore();}
}

export const traceIntlTagAlias=(ctx,script,path)=>observe(ctx,script,path,false);

export const intlTagAliasDifferenceMessage='Expected SameValue(«"und-u-ka"», «"und-u-ka-yes"») to be true';

function checkFailure(ctx,script,path,last) {
  assert.throws(()=>script.runInContext(ctx,{timeout:3500}),
    e=>Object.getPrototypeOf(e)===ctx.Test262Error.prototype&&
      e.message===intlTagAliasDifferenceMessage&&(!last||e===last()),path);
}

// Use only when the engine's first mismatch is the sixth service call.
export function observeIntlTagAliasDifference(row,source,harness,mode) {
  const {path}=row;
  intlTagAliasMetadata(row,"intlTagAliasYes");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function realm() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1500});
    assert.equal(preflightIntlTagAlias(ctx,path),10,path);
    return ctx;
  }
  checkFailure(realm(),script,path);
  return observe(realm(),script,path,true);
}
