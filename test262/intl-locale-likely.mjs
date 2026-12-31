import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Locale/constructor-non-iana-canon.js","79320d4f4c33a71c38ccbf79ddec0b00c7cb0e0a714391a9f313352990d887a5"],
  ["test/intl402/Locale/likely-subtags.js","bf0cc7e4c569f481f3d9cae54d6f261d7e61413d262ff03ea634cc66906fad68"],
  ["test/intl402/Locale/prototype/minimize/removing-likely-subtags-first-adds-likely-subtags.js","f975ba847107f6564e1bc376c1622671998174afe07c160aec7ec04ce3d11e06"]
];
const pins = new Map(entries);
const [aliases,likely,remove]=entries.map(([k])=>k);
export const localeMinimizePath = remove;
export const intlLocaleLikelySite = path => pins.has(path);
export function intlLocaleLikelyMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlLocaleLikely",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const canonical = [
  ["mo","ro","ro-Latn-RO"],
  ["es-ES-preeuro",null,"es-Latn-ES-preeuro","es-preeuro"],
  ["uz-UZ-cyrillic",null,"uz-Latn-UZ-cyrillic","uz-cyrillic"],
  ["posix"],
  ["hi-direct",null,"hi-Deva-IN-direct"],
  ["zh-pinyin",null,"zh-Hans-CN-pinyin"],
  ["zh-stroke",null,"zh-Hans-CN-stroke"],
  ["aar-x-private","aa-x-private","aa-Latn-ET-x-private"],
  ["heb-x-private","he-x-private","he-Hebr-IL-x-private"],
  ["de-u-kf",null,"de-Latn-DE-u-kf"],
  ["ces","cs","cs-Latn-CZ"],
  ["hy-arevela","hy","hy-Armn-AM"],
  ["hy-arevmda","hyw","hyw-Armn-AM"]
];
const maximum = {
  "en": "en-Latn-US",
  "en-Latn": "en-Latn-US",
  "en-Shaw": "en-Shaw-GB",
  "en-Arab": "en-Arab-US",
  "en-US": "en-Latn-US",
  "en-GB": "en-Latn-GB",
  "en-FR": "en-Latn-FR",
  "it-Kana-CA": "it-Kana-CA",
  "und": "en-Latn-US",
  "und-Thai": "th-Thai-TH",
  "und-419": "es-Latn-419",
  "und-150": "en-Latn-150",
  "und-AT": "de-Latn-AT",
  "und-Cyrl-RO": "bg-Cyrl-RO",
  "und-AQ": "en-Latn-AQ"
};
const minimum = {
  "en": "en",
  "en-Latn": "en",
  "ar-Arab": "ar",
  "en-US": "en",
  "en-GB": "en-GB",
  "en-Latn-US": "en",
  "en-Shaw-GB": "en-Shaw",
  "en-Arab-US": "en-Arab",
  "en-Latn-GB": "en-GB",
  "en-Latn-FR": "en-FR",
  "it-Kana-CA": "it-Kana-CA",
  "th-Thai-TH": "th",
  "es-Latn-419": "es-419",
  "ru-Cyrl-RU": "ru",
  "de-Latn-AT": "de-AT",
  "bg-Cyrl-RO": "bg-RO",
  "und-Latn-AQ": "en-AQ"
};
const reduced = {
  "und": "en",
  "und-Thai": "th",
  "und-419": "es-419",
  "und-150": "en-150",
  "und-AT": "de-AT",
  "aae-Latn-IT": "aae",
  "aae-Thai-CO": "aae-Thai-CO",
  "und-CW": "pap",
  "und-US": "en",
  "zh-Hant": "zh-TW",
  "zh-Hani": "zh-Hani"
};
const tails = ["","-fonipa","-a-not-assigned","-u-attr","-u-co","-u-co-phonebk","-x-private"];

function plan(path) {
  const actions=[];
  function create(input,normalized=input) { actions.push(["new",input,normalized]); }
  function call(input,method,expected,message,normalized=input) {
    create(input,normalized);
    if (method) actions.push([method,expected]);
    actions.push(["toString",expected],["same",expected,message]);
  }
  function grid(rows,method,title) {
    actions.push(["entries",Object.entries(rows)]);
    for (const [input,expected] of Object.entries(rows)) {
      call(expected,method,expected,'"'+expected+'" should be '+title);
      for (const suffix of path===likely ? tails : [""]) {
        const from=input+suffix, to=expected+suffix;
        call(from,method,to,'"'+from+'".'+method+'() should be "'+to+'"');
      }
    }
  }
  if (path===aliases) {
    for (const [input,printed,largest,shortest] of canonical) {
      const normal=printed??input;
      create(input,normal);
      for (const [method,want] of [["",normal],["maximize",largest??normal],["minimize",shortest??normal]]) {
        const access=method?"."+method+"()":"";
        call(input,method,want,'new Intl.Locale("'+input+'")'+access+'.toString() returns "'+want+'"',normal);
      }
    }
  } else if (path===likely) {
    grid(maximum,"maximize","maximal");
    grid(minimum,"minimize","minimal");
    actions.push(["throws"],["invalid","x-private"]);
  } else if (path===remove) grid(reduced,"minimize","minimal");
  else assert.fail(path);
  return actions;
}

// This checks the data-dependent projection, including explicit omissions,
// trial language/region/script outcomes and intact suffixes. There is no
// claim that ICU exposes its underlying CLDR lookup table.
export function preflightIntlLocaleLikely(ctx,path) {
  const {Locale}=ctx.Intl;
  if (path === remove) {
    for (const tag of ["und-CW","pap"]) {
      const value=new Locale(tag);
      assert.equal(value.maximize().toString(),"pap-Latn-CW",path);
      assert.equal(value.minimize().toString(),"pap",path);
    }
  }
  let current,count=0;
  for (const [name,x,y] of plan(path)) {
    if (name==="new") {
      current = new Locale(x);
      assert.equal(current.toString(),y,path+" canonical "+x);
    } else if (name==="maximize"||name==="minimize") {
      const from=current;
      current=from[name]();
      assert.notEqual(current,from,path);
      assert.equal(current.toString(),x,path+" "+name+" "+from.toString());
    } else if (name==="toString") assert.equal(current.toString(),x,path);
    else if (name==="invalid") assert.throws(()=>new Locale(x),ctx.RangeError,path);
    else if (name==="same"||name==="throws") count++;
  }
  assert.equal(count,path===aliases?39:path===likely?257:22,path);
  return count;
}

export function traceIntlLocaleLikely(ctx,script,path) {
  const expected=preflightIntlLocaleLikely(ctx,path);
  const actions=plan(path),seen=new Set(),undo=[];
  const proto=ctx.Intl.Locale.prototype, inspect=proto.toString;
  const hook=(target,key,handler)=>hookNumberUnit(undo,target,key,handler,path);
  let last,prior,count=0,abrupt;
  const next=kind=>{
    const x=actions.shift();
    assert.equal(x?.[0],kind,path);
    return x.slice(1);
  };
  function register(value,text) {
    assert.equal(seen.has(value),false,path);
    seen.add(value);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.deepEqual(Reflect.ownKeys(value),[],path);
    assert.equal(Reflect.apply(inspect,value,[]),text,path);
    last=value;
    prior=text;
    return value;
  }
  try {
    if (path!==aliases) hook(ctx.Object,"entries",{apply(fn,self,args) {
      const [rows]=next("entries");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),rows.map(([k])=>k),path);
      const pairs=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(pairs),ctx.Array.prototype,path);
      const actual=Array.from(pairs,p=>{
        assert.equal(Object.getPrototypeOf(p),ctx.Array.prototype,path);
        assert.equal(seen.has(p),false,path);
        seen.add(p);
        return Array.from(p);
      });
      assert.deepEqual(actual,rows,path);
      return pairs;
    }});
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      if (actions[0]?.[0]==="invalid") {
        assert.deepEqual(Array.from(args),next("invalid"),path);
        try { return Reflect.construct(fn,args); }
        catch(e) {
          assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
          abrupt=e;
          throw e;
        }
      }
      const [input,canonicalName]=next("new");
      assert.deepEqual(Array.from(args),[input],path);
      return register(Reflect.construct(fn,args),canonicalName);
    }});
    for (const name of ["maximize","minimize","toString"]) {
      hook(proto,name,{apply(fn,self,args) {
        const [want]=next(name);
        assert.equal(self,last,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(Reflect.apply(inspect,self,[]),prior,path);
        if (name!=="toString") return register(value,want);
        assert.equal(value,want,path);
        return value;
      }});
    }
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [want,message]=next("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[want,want,message],path);
      const result=Reflect.apply(fn,self,args);
      count++;
      return result;
    }});
    if (path===likely) hook(ctx.assert,"throws",{apply(fn,self,args) {
      next("throws");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      const result=Reflect.apply(fn,self,args);
      assert.ok(abrupt,path);
      count++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3200}),undefined,path);
    assert.deepEqual(actions,[],path);
    assert.equal(count,expected,path);
    return count;
  } finally {
    for (const restore of undo) restore();
  }
}
