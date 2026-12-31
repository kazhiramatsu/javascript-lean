import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const files=[
  ["test/intl402/PluralRules/prototype/resolvedOptions/plural-categories-order.js","9b8ca051ca537a3b48f99378b2824f3b005b9f10a2397199cf0ad9d1af2134e3"],
  ["test/intl402/PluralRules/prototype/selectRange/default-en-us.js","1bd36f2fe0d55d42cf23ef5bfad355c8034aa9087b91a1a4865f9e7c7b44c4b2"]
];
const pins=new Map(files);
const [ordered,range]=files.map(([path])=>path);
export const intlPluralDataSite=path=>pins.has(path);

export function intlPluralDataMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,path===range?"intlPluralDataRange":"intlPluralData",path);
  assert.equal(row.sha256,pins.get(path),path);
  const includes=path===ordered?["compareArray.js"]:[];
  const features=path===ordered?[]:["Intl.NumberFormat-v3"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

// Cardinal witnesses, not a copy of resolvedOptions output. The first pass
// checks the support sets independent of order, then probes the category
// function on at least one distinct number for each reachable category.
const samples={
  ar:{zero:0,one:1,two:2,few:3,many:11,other:100},
  en:{one:1,other:5},
  fa:{one:1,other:5},
  fr:{one:1,many:1000000,other:5},
  gv:{one:1,two:2,few:20,many:0.5,other:5},
  ko:{other:5},
  sl:{one:1,two:2,few:3,other:5}
};
const languages=Object.keys(samples);
const input=[[102,201],[200,200]];

function prepare(ctx,tag,path) {
  const PR=ctx.Intl.PluralRules;
  assert.deepEqual(Array.from(PR.supportedLocalesOf([tag])),[tag],path);
  const pr=new PR(tag),ro=pr.resolvedOptions();
  assert.ok(ro.locale===tag||(tag==="en-US"&&ro.locale==="en"),path+" locale "+ro.locale);
  assert.equal(ro.type,"cardinal",path);
  return {pr,ro};
}

export function preflightIntlPluralData(ctx,path) {
  assert.ok(pins.has(path),path);
  if(path===range) {
    const {pr}=prepare(ctx,"en-US",path);
    assert.equal(pr.select(1),"one",path);
    assert.equal(pr.select(2),"other",path);
    assert.equal(pr.selectRange(2,3),"other",path);
    return;
  }
  for(const tag of languages) {
    const {pr,ro}=prepare(ctx,tag,path);
    const witnesses=samples[tag];
    assert.deepEqual(Array.from(ro.pluralCategories).sort(),Object.keys(witnesses).sort(),path+" "+tag);
    for(const [category,value] of Object.entries(witnesses))
      assert.equal(pr.select(value),category,path+" "+tag+" "+value);
  }
}

function fresh(o,k,v,path) {
  assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
    {value:v,writable:true,enumerable:true,configurable:true},path);
}

export function traceIntlPluralData(ctx,script,path) {
  preflightIntlPluralData(ctx,path);
  const undo=[],seen=new Set(),proto=ctx.Intl.PluralRules.prototype;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let index=0,stage="start",receiver,actual;
  const mark=o=>{ assert.equal(seen.has(o),false,path); seen.add(o); };
  try {
    hook(ctx.Intl,"PluralRules",{construct(fn,args) {
      assert.equal(stage,"start",path);
      const tag=path===ordered?languages[index]:"en-US";
      assert.equal(typeof tag,"string",path);
      assert.deepEqual(Array.from(args),[tag],path);
      receiver=Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(receiver),proto,path);
      mark(receiver);
      stage="method";
      return receiver;
    }});
    if(path===ordered) {
      hook(proto,"resolvedOptions",{apply(fn,self,args) {
        assert.equal(stage,"method",path);
        assert.equal(self,receiver,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        mark(result);
        actual=result.pluralCategories;
        assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
        mark(actual);
        fresh(result,"pluralCategories",actual,path);
        const tag=languages[index],expected=Object.keys(samples[tag]);
        assert.deepEqual(Array.from(actual),expected,path+" "+tag);
        expected.forEach((v,i)=>fresh(actual,String(i),v,path));
        stage="compare";
        return result;
      }});
      hook(ctx.assert,"compareArray",{apply(fn,self,args) {
        assert.equal(stage,"compare",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],actual,path);
        assert.notEqual(args[1],actual,path);
        const tag=languages[index];
        assert.deepEqual(Array.from(args[1]),Object.keys(samples[tag]),path);
        assert.equal(args[2],"pluralCategories order or contents incorrect for '"+tag+"' locale",path);
        const out=Reflect.apply(fn,self,args);
        stage=++index===languages.length?"done":"start";
        return out;
      }});
    } else {
      hook(proto,"selectRange",{apply(fn,self,args) {
        assert.equal(stage,"method",path);
        assert.equal(self,receiver,path);
        assert.deepEqual(Array.from(args),input[index],path);
        actual=Reflect.apply(fn,self,args);
        assert.equal(actual,"other",path);
        stage="compare";
        return actual;
      }});
      hook(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(stage,"compare",path);
        assert.equal(self,ctx.assert,path);
        assert.deepEqual(Array.from(args),[actual,"other"],path);
        const out=Reflect.apply(fn,self,args);
        stage=++index===input.length?"done":"method";
        return out;
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(stage,"done",path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
