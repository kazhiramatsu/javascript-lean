import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Locale/prototype/getTextInfo/language-subtag-with-more-than-three-letters.js","3df1b858d1cdf181ceee703e9d080a67e24b3f6d405309cb481adfaa16412e40"],
  ["test/intl402/Locale/prototype/getTextInfo/script-metadata-rtl-is-unknown.js","4e6b9eae9d316fe6165e331ccce0f492fcb2d00eba4eb1c27e1430442d9afa55"],
  ["test/intl402/Locale/prototype/getTextInfo/script-metadata-unlisted-language-script-is-rtl.js","f5ba18264c8269926daf7e09f7a19cd53d383ce047ac33b32533faa41bdce67f"],
  ["test/intl402/Locale/prototype/getTextInfo/script-subtag-missing.js","57dfbf1fe487bf7ab31a55429f199b6dd2e235a1b3b467757a03bd0ad803d536"],
  ["test/intl402/Locale/prototype/getTextInfo/script-subtag-present.js","8b4ae21ff6a80dd8f6d79599d6f5d6e917210f302ff8f0591b0437394e88253e"],
  ["test/intl402/Locale/prototype/getTextInfo/script-unregistered-or-privateuse.js","6f14575c2afecbe08a998c3f53073dc4cd8ac5ebeadecf852512426e40b2fe79"],
  ["test/intl402/Locale/prototype/maximize/language-subtag-with-more-than-three-letters.js","d4a3d6f14e7a5fa2721a2c1f0ec3ef15b182a45d64361216409ac70108b1d3f7"]
];
const pins=new Map(entries);
const [long,metadata,unlisted,missing,present,unregistered,max]=entries.map(([k])=>k);
const differences=new Map([[long,"abcdefgh"],[metadata,"und-Zyyy"],[unlisted,"ar-Zxxx"],
  [missing,"tlh"],[unregistered,"und-Aaaa"]]);
export const intlLocaleDirectionSite=path=>path===present||path===max;
export const intlLocaleDirectionDifferenceSite=path=>differences.has(path);

function metadataCheck(row) {
  const {path}=row;
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale","Intl.Locale-info"],[],
      ["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function intlLocaleDirectionMetadata(row,profile) {
  assert.ok(intlLocaleDirectionSite(row.path),row.path);
  assert.equal(profile,"intlLocaleDirection",row.path);
  metadataCheck(row);
}
export function intlLocaleDirectionDifferenceMetadata(row,profile) {
  assert.ok(intlLocaleDirectionDifferenceSite(row.path),row.path);
  assert.equal(profile,"intlLocaleDirectionDifference",row.path);
  metadataCheck(row);
}

function withLocale(tag) {return 'with locale "' + tag + '"';}
function missingLabel(tag) {return 'maximized script is undefined for locale "' + tag + '"';}
function unlistedLabel(tag) {return "with locale '" + tag + "'";}
const maxLabel='can\'t infer script for locale "abcdefgh" by adding likely subtags';

export function intlLocaleDirectionDifferenceMessage(path) {
  assert.ok(differences.has(path),path);
  const tag=differences.get(path);
  if(path===unlisted) return unlistedLabel(tag);
  return (path===missing?missingLabel(tag):withLocale(tag))+
    ' Expected SameValue(«"ltr"», «undefined») to be true';
}

export function preflightIntlLocaleDirection(ctx,path) {
  assert.ok(intlLocaleDirectionSite(path),path);
  const Locale=ctx.Intl.Locale;
  if(path===present) {
    for(const [tag,value] of [["fa-Latn","ltr"],["fr-Arab","rtl"]])
      assert.equal(new Locale(tag).getTextInfo().direction,value,path);
    return 10;
  }
  const l=new Locale("abcdefgh");
  assert.equal(l.language,"abcdefgh",path);
  assert.equal(l.maximize().script,undefined,path);
  return 1;
}

// The successful and failing prefixes include all method calls on both
// identities. Never use the direction of the base language for an explicit
// unknown script in the reference procedure.
function plan(path) {
  const events=[];
  if(path===present) {
    for(const [script,dir] of [["Latn","ltr"],["Arab","rtl"]]) {
      for(const lang of ["und","en","ar","tlh","qfz"]) {
        const tag=lang+"-"+script;
        events.push(["new",tag],["text",false,dir],["same",dir,dir,withLocale(tag)]);
      }
    }
  } else if(path===max) {
    events.push(["new","abcdefgh"],["maximize","abcdefgh"],["script",undefined],
      ["same",undefined,undefined,maxLabel]);
  } else if(path===missing) {
    for(const [tag,maximal,code,dir] of [["und","en-Latn-US","Latn","ltr"],
      ["en","en-Latn-US","Latn","ltr"],["ar","ar-Arab-EG","Arab","rtl"],
      ["tlh","tlh",undefined,"ltr"]]) {
      events.push(["new",tag],["maximize",maximal],["text",false,dir],["text",true,dir],
        ["same",dir,dir,"same direction as maximized locale, "+withLocale(tag)],["script",code]);
      if(code===undefined) events.push(["fail",dir,undefined,missingLabel(tag)]);
    }
  } else {
    const tag=differences.get(path);
    events.push(["new",tag],["text",false,"ltr"],path===unlisted?
      ["false",false,unlistedLabel(tag)]:["fail","ltr",undefined,withLocale(tag)]);
  }
  return events;
}

function failure(ctx,script,path,origin) {
  const message=intlLocaleDirectionDifferenceMessage(path);
  assert.throws(()=>script.runInContext(ctx,{timeout:2400}),e=>
    Object.getPrototypeOf(e)===ctx.Test262Error.prototype && e.message===message &&
    (!origin||e===origin()),path);
}

function traced(ctx,script,path) {
  const events=plan(path),undo=[],proto=ctx.Intl.Locale.prototype,seen=new Set();
  let loc,maximized,error,checked=0;
  const hook=(obj,k,h)=>hookNumberUnit(undo,obj,k,h,path);
  const observe=(...event)=>assert.deepEqual(event,events.shift(),path);
  const mark=obj=>{assert.equal(seen.has(obj),false,path);seen.add(obj);};
  const isDifference=differences.has(path);
  try {
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      observe("new",...args);
      loc=Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(loc),proto,path);
      mark(loc);
      maximized=undefined;
      return loc;
    }});
    hook(proto,"maximize",{apply(fn,self,args) {
      assert.equal(self,loc,path);
      assert.equal(args.length,0,path);
      maximized=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(maximized),proto,path);
      mark(maximized);
      observe("maximize",String(maximized));
      return maximized;
    }});
    const desc=Object.getOwnPropertyDescriptor(proto,"script");
    Object.defineProperty(proto,"script",{...desc,get:new Proxy(desc.get,{
      apply(fn,self,args) {
        assert.equal(self,maximized,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        observe("script",result);
        return result;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"script",desc));
    hook(proto,"getTextInfo",{apply(fn,self,args) {
      assert.ok(self===loc||(maximized!==undefined&&self===maximized),path);
      assert.equal(args.length,0,path);
      const r=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
      mark(r);
      const value=r.direction;
      assert.deepEqual(Object.getOwnPropertyDescriptor(r,"direction"),
        {value,writable:true,enumerable:true,configurable:true},path);
      observe("text",self===maximized,value);
      return r;
    }});
    const check=direct=>({apply(fn,self,args) {
      const code=direct?"false":events[0]?.[0];
      if(!direct) {
        assert.equal(self,ctx.assert,path);
        assert.ok(code==="same"||code==="fail",path);
      }
      observe(code,...args);
      try {
        const result=Reflect.apply(fn,self,args);
        assert.equal(code,"same",path);
        checked++;
        return result;
      } catch(e) {
        assert.equal(events.length,0,path);
        assert.ok(code==="false"||code==="fail",path);
        error=e;
        throw e;
      }
    }});
    if(path===unlisted) hook(ctx,"assert",check(true));
    else hook(ctx.assert,"sameValue",check(false));
    if(isDifference) failure(ctx,script,path,()=>error);
    else assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.deepEqual(events,[],path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}

export function traceIntlLocaleDirection(ctx,script,path) {
  const expected=preflightIntlLocaleDirection(ctx,path),n=traced(ctx,script,path);
  assert.equal(n,expected,path);
  return n;
}

export function observeIntlLocaleDirectionDifference(row,source,harness,mode) {
  const {path}=row;
  intlLocaleDirectionDifferenceMetadata(row,"intlLocaleDirectionDifference");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  failure(fresh(),script,path);
  const n=traced(fresh(),script,path);
  assert.equal(n,path===missing?4:0,path);
  return n;
}
