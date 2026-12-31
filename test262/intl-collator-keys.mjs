import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Collator/prototype/resolvedOptions/resolved-case-first-unicode-extensions-and-options.js","a420dc0463711eff63295478d2cf3d81a16e0b1bd13fe2c6946f6dc3af655ce5"],
  ["test/intl402/Collator/prototype/resolvedOptions/resolved-collation-unicode-extensions-and-options.js","90285ec092e99fa17c3c81762c595281ca07de286c47ba3e012a57ffb3e1e165"],
  ["test/intl402/Collator/prototype/resolvedOptions/resolved-numeric-unicode-extensions-and-options.js","cb6f9ca6a869b351fb25ca9edb93f9064ac83cb2bfdf5ed4b20889f05c2a5581"],
  ["test/intl402/Collator/unicode-ext-seq-in-private-tag.js","376c51837b858e4969d2d4f611c56652a82152a714b50b63e99270bdb10f4bf7"],
  ["test/intl402/Collator/unicode-ext-seq-with-attribute.js","2906b56e4da2dc159c6b84e493fbf31fbf787fecce44c66f0b03e953de0b37f6"],
  ["test/intl402/Collator/unicode-ext-value-collation.js","381701876e925024b0e93c4ade9c5f855898072d2a83ee95b51d67aab42242f5"]
];
const paths=new Map(entries);
const [casing,co,numeric,privateUse,attr,usage]=entries.map(([path])=>path);
// Newer V8 drops overridden Unicode keys from the resolved language tag.
export const collatorResolutionPath = co;
export const collatorResolutionSite = path => path === co || path === casing || path === numeric;
export const collatorResolutionProfile = profile => profile === "intlCollatorKeysCo" || profile === "intlCollatorKeys";
const sizes = new Map([[casing,18],[co,8],[numeric,12],[privateUse,1],[attr,2],[usage,18]]);
export const collatorAssertions = path => sizes.get(path);
const tagFiles=new Set([privateUse,attr]);

export function intlCollatorKeysProfile(path) {
  if (!paths.has(path)) return undefined;
  if (tagFiles.has(path)) return "intlCollatorKeysTag";
  if (path===usage) return "intlCollatorKeysUsage";
  if (path===co) return "intlCollatorKeysCo";
  return "intlCollatorKeys";
}
export const intlCollatorKeysSite=path=>paths.has(path);
export function intlCollatorKeysMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorKeysProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const cases=["lower","upper","false"];
// The false extension is paired with upper before lower in the source.
const caseRequests=[
  ["lower","upper"],["lower","false"],["upper","lower"],["upper","false"],
  ["false","upper"],["false","lower"],...cases.map(x=>[x,x])
];
const numRequests=[["false",true],["true",false],["",false],["true",true],["",true],["false",false]];
const collationRequests=[
  ["de-u-co-phonebk","pinyin","de-u-co-phonebk","phonebk"],
  ["en-u-co-phonebk","pinyin","en","default"],
  ["de-u-co-phonebk","eor","de","eor"],
  ["de-u-co-phonebk","phonebk","de-u-co-phonebk","phonebk"]
];
const usageRequests=[
  [],["phonebk"],["invalid"],["standard"],["standard","search"],["standard","sort"],
  ["search"],["search","search"],["search","sort"]
];
function table(path) {
  if (path===co) return ["collation",collationRequests];
  if (path===casing) return ["caseFirst",caseRequests.map(([x,y])=>{
    const locale="en-u-kf-"+x;
    return [locale,y,x===y ? locale : "en",y];
  })];
  assert.equal(path,numeric,path);
  return ["numeric",numRequests.map(([x,y])=>{
    const input="en-u-kn"+(x ? "-"+x : "");
    return [input,y,((x!=="false")===y ? "en-u-kn"+(y ? "" : "-false") : "en"),y];
  })];
}

function own(ctx,path,object,key,value) {
  assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(object,key),
    {value,writable:true,enumerable:true,configurable:true},path+" ."+key);
}

export function preflightIntlCollatorKeys(ctx,path) {
  assert.ok(paths.has(path),path);
  if (path===attr) return 2;
  if (path===privateUse) return 1;
  const read=(locale,option)=>new ctx.Intl.Collator(locale,option).resolvedOptions();
  if (path===usage) {
    // Only the absence of "invalid" depends on collation data in these calls.
    const control=read("de-DE",{collation:"invalid"});
    own(ctx,path,control,"usage","sort");
    own(ctx,path,control,"collation","default");
    return 2*usageRequests.length;
  }
  const [field,rows]=table(path);
  // Independent single-option probes, with no extension on the input.
  const controls=path===co ? [
    ["de","phonebk","phonebk"],["de","eor","eor"],["de","pinyin","default"],
    ["en","phonebk","default"],["en","pinyin","default"]
  ] : (path===casing ? cases : [true,false]).map(x=>["en",x,x]);
  for (const [locale,option,value] of controls) {
    const ro=read(locale,{[field]:option});
    // These probes establish the selected language and membership only.
    // An engine can append the chosen option to a bare request. Exact
    // resolved tags for extension plus option are checked by the Script.
    own(ctx,path,ro,"locale",ro.locale);
    assert.equal(new ctx.Intl.Locale(ro.locale).baseName,locale,path);
    own(ctx,path,ro,field,value);
  }
  // Even optional fields must be present here. The Lean theorem covers
  // engines that skip these assertions, but the trace must exercise them.
  return 2*rows.length;
}

function events(path) {
  const list=[];
  const add=(...event)=>list.push(event);
  const check=(x,msg)=>add("sameValue",x,x,msg);
  if (path===privateUse) {
    add("new","de-x-u-co-phonebk");
    add("resolvedOptions",0);
    add("sameValue","default","default");
  } else if (path===attr) {
    add("new","de-u-attrval-co-phonebk");
    add("new","de-u-co-phonebk");
    add("resolvedOptions",0);
    add("resolvedOptions",1);
    add("sameValue"); add("sameValue");
  } else if (path===usage) {
    for (const [i,[key,mode]] of usageRequests.entries()) {
      add("new",["de-DE"+(key ? "-u-co-"+key : "")],mode ? {usage:mode} : undefined);
      add("resolvedOptions",i);
      add("notSameValue",i);
      add("resolvedOptions",i);
      check(mode??"sort",(mode ? "Usage" : "Default usage")+" mismatch.");
    }
  } else {
    const [field,rows]=table(path);
    for (const [i,[input,option,locale,value]] of rows.entries()) {
      add("new",input,{[field]:option});
      add("resolvedOptions",i);
      for (const [key,x] of [["locale",locale],[field,value]]) {
        check(x,"Resolved "+key+" for locale="+input+" with "+field+"="+option);
      }
    }
  }
  return list;
}

export function traceIntlCollatorKeys(ctx,script,path) {
  const count=preflightIntlCollatorKeys(ctx,path);
  const actions=events(path),undo=[],created=[],results=[];
  const proto=ctx.Intl.Collator.prototype;
  const step=key=>{
    const [called,...xs]=actions.shift()??[];
    assert.equal(called,key,path);
    return xs;
  };
  const hook=(owner,key,hooks)=>hookNumberUnit(undo,owner,key,hooks,path);
  let done=0;
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args) {
      const want=step("new");
      assert.equal(args.length,want.length,path);
      if (Array.isArray(want[0])) {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),want[0],path);
      } else assert.equal(args[0],want[0],path);
      if (want[1]===undefined) assert.equal(args[1],undefined,path);
      else {
        assert.deepEqual(Reflect.ownKeys(args[1]),Reflect.ownKeys(want[1]),path);
        for (const [key,value] of Object.entries(want[1])) own(ctx,path,args[1],key,value);
      }
      const value=Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!created.includes(value),path);
      created.push(value);
      return value;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      const [i]=step("resolvedOptions");
      assert.equal(args.length,0,path);
      assert.equal(self,created[i],path);
      const ro=Reflect.apply(fn,self,args);
      assert.ok(!results.includes(ro),path);
      assert.equal(typeof ro.locale,"string",path);
      own(ctx,path,ro,"locale",ro.locale);
      if (tagFiles.has(path)) {
        assert.equal(typeof ro.collation,"string",path);
        own(ctx,path,ro,"collation",ro.collation);
        if (path===privateUse) assert.equal(ro.collation,"default",path);
        if (i===1) {
          assert.equal(ro.locale,results[0].locale,path);
          assert.equal(ro.collation,results[0].collation,path);
        }
      } else if (path===usage) {
        const [key,mode]=usageRequests[i];
        own(ctx,path,ro,"usage",mode??"sort");
        own(ctx,path,ro,"collation",ro.collation);
        assert.ok(ro.collation==="default" || (key==="phonebk"&&ro.collation==="phonebk"),path);
        if (results.length%2===1) {
          const prior=results.at(-1);
          assert.equal(ro.collation,prior.collation,path);
          assert.equal(ro.locale,prior.locale,path);
        }
      } else {
        const [field,rows]=table(path);
        own(ctx,path,ro,"locale",rows[i][2]);
        own(ctx,path,ro,field,rows[i][3]);
      }
      results.push(ro);
      return ro;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      const expected=step("sameValue");
      if (path===attr) {
        const field=["locale","collation"][done];
        expected.push(results[1][field],results[0][field]);
      }
      assert.deepEqual(Array.from(args),expected,path);
      const result=Reflect.apply(fn,self,args);
      done++;
      return result;
    }});
    if (path===usage) hook(ctx.assert,"notSameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      const [i]=step("notSameValue");
      const [key]=usageRequests[i],actual=results.at(-1).collation;
      const allowed=key==="phonebk"?["phonebk","default"]:["default"];
      const msg=(key?'Collation for "'+key:"Default collation")+
        '" should be '+allowed.join(" or ")+", but is "+actual+".";
      assert.deepEqual(Array.from(args),[allowed.indexOf(actual),-1,msg],path);
      const result=Reflect.apply(fn,self,args);
      done++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3200}),undefined,path);
    assert.deepEqual(actions,[],path);
    assert.equal(done,count,path);
    return done;
  } finally {
    for (const restore of undo) restore();
  }
}
