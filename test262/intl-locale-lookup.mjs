import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Locale/prototype/getCollations/language-subtag-with-more-than-three-letters.js","7f716000f3fc49af0fc013a794b0b462f510cd089eb16acd3f4a0a88998ff7ff"],
  ["test/intl402/Locale/prototype/getCollations/und-language.js","f757f210ee7da9b01199c28f6d659108e397cce48df4b70f4a40bcd156442384"],
  ["test/intl402/Locale/prototype/getNumberingSystems/language-subtag-with-more-than-three-letters.js","6447a4b9ae62478ca44f2f5301788dab7de7f860af85c5e17af949cd6928bc2c"],
  ["test/intl402/Locale/prototype/getNumberingSystems/lookup-locale-by-prefix.js","5552a6f1f2c2642b6bf10396648f8cfec91721dede1e7caf57a06dbc3f068cb0"],
  ["test/intl402/Locale/prototype/getNumberingSystems/unsupported-defaults-to-latn.js","f809f5e898a7d3cf554c5f59f905988a60b11d67db4dc5b6cdd3207967cc1d84"],
  ["test/intl402/Locale/prototype/getCollations/output-array-is-sorted.js","42fc7c7d51c307bf5874b9622ab95aebba1156b1c28e52cfc2e06e7e5bad71f6"],
  ["test/intl402/Locale/prototype/getCollations/collations-supported-by-collator.js","aa3bccfb64517fdd5ec9e2b84088ceb79e51d06008983c6905237f8282162c36"]
];
const pins = new Map(entries);
const [longCo, roots, longNu, byPrefix, byFit, sorted, resolved] = entries.map(([name]) => name);
const locales = ["en","ar","bn","de","es","fi","ja","kn","ko","ln","si","sv","vi","zh"];
const und = ["und","und-US","und-Latn","und-Latn-US","und-u-ca-gregory","und-US-u-nu-latn"];
const privateTags = ["qfz","qga-DE","qgb-ES","qgc-KR","qtz-CN"];
const defaults = ["emoji","eor"];

export function intlLocaleLookupProfile(path) {
  if (!pins.has(path)) return undefined;
  if (path === sorted) return "intlLocaleLookupOrder";
  if (path === resolved) return "intlLocaleLookupResolve";
  return "intlLocaleLookup";
}

export function intlLocaleLookupMetadata(row,profile) {
  const { path } = row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,intlLocaleLookupProfile(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale","Intl.Locale-info"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function inspect(ctx,path,value) {
  assert.equal(Array.isArray(value),true,path);
  assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
  const copy=Array.from(value);
  assert.deepEqual(Reflect.ownKeys(value),[...copy.keys()].map(String).concat("length"),path);
  for (const [i,text] of copy.entries()) {
    assert.equal(typeof text,"string",path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,String(i)),
      { value:text,writable:true,enumerable:true,configurable:true },path);
  }
  return copy;
}

function schedule(ctx,path) {
  assert.ok(pins.has(path),path);
  const {Locale,NumberFormat,Collator}=ctx.Intl;
  const events=[];
  let count=0;
  const support=(C,tag,lookup,want)=>{
    const value=lookup ? C.supportedLocalesOf(tag,{localeMatcher:"lookup"}) : C.supportedLocalesOf(tag);
    assert.deepEqual(inspect(ctx,path,value),want,path+" "+tag);
  };
  if (path===longCo || path===roots) {
    // Only the 2026 rule can consult DefaultLocale. Check the data in a
    // matched default row without relying on a process LC_ALL setting.
    const home=new Collator().resolvedOptions().locale;
    assert.match(home,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-(?:[A-Z]{2}|\d{3}))?$/u,path);
    assert.notEqual(home.split("-")[0],"und",path);
    support(Collator,home,true,[home]);
    assert.deepEqual(inspect(ctx,path,new Locale(home).getCollations()),defaults,path);
  }

  function test(tag) {
    const loc=new Locale(tag), numbers=path===longNu || path===byPrefix || path===byFit;
    const method=numbers?"getNumberingSystems":"getCollations";
    const returned=inspect(ctx,path,loc[method]());
    assert.equal(loc.toString(),tag,path);
    const root=path===roots && und.includes(tag);
    const label='with locale "'+tag+'"';
    if (numbers) {
      if (path===byPrefix || path===byFit) {
        support(NumberFormat,tag,true,[]);
        if (path===byFit) support(NumberFormat,tag,false,[]);
        events.push(["support","NumberFormat",tag,path===byPrefix,[]]);
      } else if (tag==="abcdefgh") support(NumberFormat,tag,true,[]);
      else assert.equal(loc.numberingSystem,"arab",path);
      assert.deepEqual(returned,tag.endsWith("-nu-arab")?["arab"]:["latn"],path);
    } else if (path===sorted || path===resolved) {
      assert.deepEqual(returned,[...returned].sort(),path+" "+tag);
      if (path===resolved) {
        support(Collator,tag,true,[tag]);
        support(Collator,tag,false,[tag]);
        assert.equal(new Collator(tag).resolvedOptions().locale,tag,path);
        assert.ok(returned.length>0,path+" "+tag);
        events.push(["support","Collator",tag,false,[tag]]);
        for (const v of returned) {
          assert.match(v,/^[a-z0-9]{3,8}$/u,path);
          assert.notEqual(v,"standard",path);
          assert.notEqual(v,"search",path);
        }
      }
    } else if (tag.endsWith("-co-phonebk")) {
      assert.equal(loc.collation,"phonebk",path);
      assert.deepEqual(returned,["phonebk"],path);
    } else {
      support(Collator,tag,true,[]);
      assert.deepEqual(returned,defaults,path+" "+tag);
    }
    events.push(["locale",tag]);
    if (root) {
      assert.equal(loc.language,"und",path);
      events.push(["language"],["same","und",tag+" must have language subtag 'und'"]);
      count++;
    }
    events.push([method,returned]);
    if (path===resolved) {
      for (const v of returned) {
        events.push(["collator",tag,v],["resolve",tag,v],["same",v,label]);
        count++;
      }
    } else {
      const msg=path===roots
        ? "getCollations() for "+(root?"":"unavailable locale ")+tag+" must return the root collations"
        : label;
      events.push(["array",returned,msg]);
      count++;
    }
  }

  const tags=path===longCo ? ["abcdefgh","abcdefgh-u-co-phonebk"]
    : path===longNu ? ["abcdefgh","abcdefgh-u-nu-arab"]
    : path===roots ? [...und,...privateTags] : path===byPrefix ? ["und-BD","und-SA"]
    : path===byFit ? ["und","tlh","qfz"]
    : path===sorted ? ["en","und",...locales.slice(1)] : locales;
  for (const tag of tags) test(tag);
  assert.ok(count>0,path);
  return {events,count};
}

export const preflightIntlLocaleLookup=(ctx,path)=>schedule(ctx,path).count;

export function traceIntlLocaleLookup(ctx,script,path) {
  const {events,count}=schedule(ctx,path);
  const undo=[], allocated=new Set();
  const hook=(obj,k,h)=>hookNumberUnit(undo,obj,k,h,path);
  const proto=ctx.Intl.Locale.prototype;
  const next=kind=>{
    const event=events.shift();
    assert.equal(event?.[0],kind,path);
    return event.slice(1);
  };
  const fresh=value=>{
    assert.equal(allocated.has(value),false,path);
    allocated.add(value);
    return value;
  };
  let loc, actual, active, checked=0;
  try {
    if (path===roots) {
      const d=Object.getOwnPropertyDescriptor(proto,"language");
      Object.defineProperty(proto,"language",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
        next("language");
        assert.equal(self,loc,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,"und",path);
        return value;
      }})});
      undo.unshift(()=>Object.defineProperty(proto,"language",d));
    }
    for (const method of ["getCollations","getNumberingSystems"]) {
      hook(proto,method,{apply(fn,self,args) {
        const [want]=next(method);
        assert.equal(self,loc,path);
        assert.equal(args.length,0,path);
        actual=fresh(Reflect.apply(fn,self,args));
        assert.deepEqual(inspect(ctx,path,actual),want,path);
        return actual;
      }});
    }
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      assert.deepEqual(Array.from(args),next("locale"),path);
      loc=fresh(Reflect.construct(fn,args));
      assert.equal(Object.getPrototypeOf(loc),proto,path);
      return loc;
    }});
    for (const service of ["NumberFormat","Collator"]) {
      hook(ctx.Intl[service],"supportedLocalesOf",{apply(fn,self,args) {
        const [name,tag,lookup,want]=next("support");
        assert.equal(name,service,path);
        assert.equal(self,ctx.Intl[service],path);
        assert.equal(args[0],tag,path);
        assert.equal(args.length,lookup?2:1,path);
        if (lookup) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),["localeMatcher"],path);
          assert.equal(args[1].localeMatcher,"lookup",path);
        }
        const value=fresh(Reflect.apply(fn,self,args));
        assert.deepEqual(inspect(ctx,path,value),want,path);
        return value;
      }});
    }
    if (path===resolved) {
      const origin=ctx.Intl.Collator.prototype;
      hook(origin,"resolvedOptions",{apply(fn,self,args) {
        const [locale,co]=next("resolve");
        assert.equal(self,active,path);
        assert.equal(args.length,0,path);
        const value=fresh(Reflect.apply(fn,self,args));
        assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
        assert.ok(value.locale === locale || value.locale === locale+"-u-co-"+co,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(value,"collation"),
          { value:co,writable:true,enumerable:true,configurable:true },path);
        return value;
      }});
      hook(ctx.Intl,"Collator",{construct(fn,args) {
        const [name,co]=next("collator");
        assert.equal(args.length,2,path);
        assert.equal(args[0],name,path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["collation"],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"collation"),
          { value:co,writable:true,enumerable:true,configurable:true },path);
        active=fresh(Reflect.construct(fn,args));
        assert.equal(Object.getPrototypeOf(active),origin,path);
        return active;
      }});
    }
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      const [want,message]=next("array");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[2],message,path);
      assert.equal(args[0],actual,path);
      assert.deepEqual(inspect(ctx,path,args[0]),want,path);
      assert.deepEqual(inspect(ctx,path,fresh(args[1])),want,path);
      const v=Reflect.apply(fn,self,args);
      checked++;
      return v;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [want,message]=next("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[want,want,message],path);
      const v=Reflect.apply(fn,self,args);
      checked++;
      return v;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.deepEqual(events,[],path);
    assert.equal(checked,count,path);
    return checked;
  } finally {
    for (const restore of undo) restore();
  }
}
