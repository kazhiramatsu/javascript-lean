import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Locale/likely-subtags-grandfathered.js","21fbdf44641fd89f6f883677851048e75ae361847a5c896de2bd8c9211c43b7e"]
];
const pins=new Map(entries);
export const intlLocaleLegacySite=path=>pins.has(path);
export function intlLocaleLegacyMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,"intlLocaleLegacy",path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const early=["en-GB-oed","i-ami","i-bnn","i-default","i-enochian","i-hak","i-klingon","i-lux","i-mingo","i-navajo","i-pwn","i-tao","i-tay","i-tsu","sgn-BE-FR","sgn-BE-NL","sgn-CH-DE"];
const late=["no-bok","no-nyn","zh-min","zh-min-nan"];
const rows=[
  ["art-lojban","jbo","jbo-Latn-001"],
  ["cel-gaulish","xtg"],
  ["zh-guoyu","zh","zh-Hans-CN"],
  ["zh-hakka","hak","hak-Hans-CN"],
  ["zh-xiang","hsn","hsn-Hans-CN"]
];
const tails=["fonipa","a-not-assigned","u-attr","u-co","u-co-phonebk","x-private"];

function actions() {
  const q=[];
  const bad=tag=>q.push(["throws"],["invalid",tag]);
  function chains(name,large,extra) {
    function record(methods,want,msg) {
      let receiver="base";
      for(const method of methods) {
        const max=method==="M";
        q.push([max?"maximize":"minimize",receiver,max?large:name]);
        receiver="result";
      }
      q.push(["toString",receiver,want],["same",want,...(extra?[]:[msg])]);
    }
    record("",name,"canonical");
    record("M",large,"maximized once");
    record("MM",large,"maximized twice");
    record("m",name,"minimized once");
    record("mm",name,"minimized twice");
    record("Mm",name,"maximized then minimized");
    record("mM",large,"minimized then maximized");
  }
  early.forEach(bad);
  for (const [s,normal,max=normal] of rows) {
    q.push(["new",s,normal]);
    chains(normal,max,false);
  }
  late.forEach(bad);
  for (const [s,normal,max=normal] of rows) {
    for (const [method,want] of [["maximize",max],["minimize",normal]]) {
      q.push(["new",normal+"-x-0",normal+"-x-0"],[method,"base",want+"-x-0"],
        ["toString","result",want+"-x-0"],["slice",want]);
    }
    for (const x of tails) {
      const name=normal+"-"+x, large=max+"-"+x;
      q.push(["new",s+"-"+x,name],["test",x]);
      if (x==="fonipa") q.push(["replace",name],["replace",large],["replace",name]);
      chains(name,large,true);
    }
  }
  return q;
}

export function preflightIntlLocaleLegacy(ctx,path) {
  assert.ok(pins.has(path),path);
  const {Locale}=ctx.Intl;
  for (const [s,normal,max=normal] of rows) {
    const l=new Locale(s);
    assert.equal(l.toString(),normal,path+" "+s);
    assert.equal(l.maximize().toString(),max,path+" "+s);
    assert.equal(l.minimize().toString(),normal,path+" "+s);
    const privateTag=new Locale(normal+"-x-0");
    assert.equal(privateTag.maximize().toString(),max+"-x-0",path);
    assert.equal(privateTag.minimize().toString(),normal+"-x-0",path);
    for(const x of tails) {
      const t=new Locale(s+"-"+x);
      assert.equal(t.toString(),normal+"-"+x,path);
      assert.equal(t.maximize().toString(),max+"-"+x,path);
      assert.equal(t.minimize().toString(),normal+"-"+x,path);
    }
  }
  return 266;
}

export function traceIntlLocaleLegacy(ctx,script,path) {
  const count=preflightIntlLocaleLegacy(ctx,path);
  const events=actions(), undo=[], all=new Map();
  const hook=(target,key,handler)=>hookNumberUnit(undo,target,key,handler,path);
  const proto=ctx.Intl.Locale.prototype, inspect=proto.toString;
  let base, result, error, checked=0, caught=0;
  function fresh(o,tag) {
    assert.equal(all.has(o),false,path);
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.deepEqual(Reflect.ownKeys(o),[],path);
    assert.equal(Reflect.apply(inspect,o,[]),tag,path);
    all.set(o,tag);
    return o;
  }
  function next(label) {
    const x=events.shift();
    assert.equal(x?.[0],label,path);
    return x.slice(1);
  }
  try {
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      if (events[0]?.[0]==="invalid") {
        assert.deepEqual(Array.from(args),next("invalid"),path);
        try { return Reflect.construct(fn,args); }
        catch(e) {
          assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
          error=e;
          throw e;
        }
      }
      const [tag,canonical]=next("new");
      assert.deepEqual(Array.from(args),[tag],path);
      result=undefined;
      base=fresh(Reflect.construct(fn,args),canonical);
      return base;
    }});
    for (const name of ["maximize","minimize","toString"]) {
      hook(proto,name,{apply(fn,self,args) {
        const [from,want]=next(name);
        assert.equal(args.length,0,path);
        assert.equal(self,from==="base"?base:result,path);
        const v=Reflect.apply(fn,self,args);
        assert.equal(Reflect.apply(inspect,self,[]),all.get(self),path);
        if (name==="toString") assert.equal(v,want,path);
        else result=fresh(v,want);
        return v;
      }});
    }
    hook(ctx.String.prototype,"slice",{apply(fn,self,args) {
      if (events[0]?.[0]!=="slice") return Reflect.apply(fn,self,args);
      const [want]=next("slice");
      assert.equal(self,want+"-x-0",path);
      assert.deepEqual(Array.from(args),[0,-4],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,want,path);
      return out;
    }});
    hook(ctx.RegExp.prototype,"test",{apply(fn,self,args) {
      if (events[0]?.[0]!=="test") return Reflect.apply(fn,self,args);
      const [tail]=next("test");
      assert.equal(Object.getPrototypeOf(self),ctx.RegExp.prototype,path);
      assert.equal(self.flags,"i",path);
      assert.deepEqual(Array.from(args),[tail],path);
      const yes=Reflect.apply(fn,self,args);
      assert.equal(yes,tail==="fonipa",path);
      return yes;
    }});
    hook(ctx.String.prototype,"replace",{apply(fn,self,args) {
      if (events[0]?.[0]!=="replace") return Reflect.apply(fn,self,args);
      const [want]=next("replace");
      assert.equal(self,want,path);
      assert.equal(args.length,2,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.RegExp.prototype,path);
      assert.equal(args[0].flags,"i",path);
      const mark="-fonipa";
      let n=0;
      const callback=new Proxy(args[1],{apply(f,that,ps) {
        n++;
        assert.deepEqual(Array.from(ps),[mark,mark,"fonipa",want.length-mark.length,want],path);
        const replacement=Reflect.apply(f,that,ps);
        assert.equal(replacement,mark,path);
        return replacement;
      }});
      const value=Reflect.apply(fn,self,[args[0],callback]);
      assert.equal(value,want,path);
      assert.equal(n,1,path);
      return value;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [want,...rest]=next("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[want,want,...rest],path);
      const v=Reflect.apply(fn,self,args);
      checked++;
      return v;
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      next("throws");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      error=undefined;
      const v=Reflect.apply(fn,self,args);
      assert.ok(error,path);
      caught++;
      return v;
    }});
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(events.length,0,path);
    assert.equal(caught,21,path);
    assert.equal(checked,245,path);
    assert.equal(caught+checked,count,path);
    for (const [obj,tag] of all) assert.equal(Reflect.apply(inspect,obj,[]),tag,path);
    return count;
  } finally {
    for (const restore of undo) restore();
  }
}
