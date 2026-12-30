import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Collator/prototype/compare/bound-to-collator-instance.js","e6c80436c9cbe8221f1aaaed40eceacd4441c205b0b36dcc47a67f34d8033d28"],
  ["test/intl402/String/prototype/localeCompare/returns-same-results-as-Collator.js","2bb61d1d74fac4e4e42240dd66dcded8e94ca08d14960e9b59d3b5e79e69c92e"]
];
const paths=new Map(entries);
const [[bound],[local]]=entries;
export const intlCollatorSortSite=path=>paths.has(path);
export function intlCollatorSortProfile(path) {
  if (path===bound) return "intlCollatorSort";
  if (path===local) return "intlCollatorSortLocale";
}
export function intlCollatorSortMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorSortProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],
      ["sloppy","strict"]],path);
}

// Finite order domain. Distinguish the composed and decomposed strings
// even if the comparator treats them as equal. Caps are not samples.
const domain=["d","O","od","oe","of","\u00f6","o\u0308","X","y","Z","Z.",
  "\u{20bb7}野家","吉野家","!A","A","b","C"];
const roster=[undefined,"de","de-u-co-phonebk","en","ja","sv"].flatMap(tag=>
  [undefined,{usage:"search"},{sensitivity:"base",ignorePunctuation:true}]
    .map(opts=>[tag===undefined?undefined:[tag],opts]));
const sign=x=>x<0?-1:x>0?1:0;
function number(x,path) {
  assert.equal(typeof x,"number",path);
  assert.ok(!Number.isNaN(x),path);
  return sign(x);
}

export function preflightIntlCollatorSort(ctx,path) {
  assert.ok(paths.has(path),path);
  if (path===local) {
    // Cross-instance sign stability is an additional data assumption.
    // Do not infer it merely from the existence of a supported locale.
    const f=ctx.String.prototype.localeCompare;
    let n=0;
    for (const [loc,opt] of roster) {
      const compare=new ctx.Intl.Collator(loc,opt).compare;
      for (const a of domain) for (const b of domain) {
        const cmp=Reflect.apply(f,a,[b,loc,opt]);
        assert.equal(number(cmp,path),number(compare(a,b),path),path);
        n++;
      }
    }
    assert.equal(n,5202,path);
  }
  return roster.length;
}

function stable(xs,compare) {
  const out=[];
  for (const x of xs) {
    let k=out.length;
    while (k>0 && compare(x,out[k-1])<0) k--;
    out.splice(k,0,x);
  }
  return out;
}

export function traceIntlCollatorSort(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const undo=[];
  const hook=(obj,key,wrap)=>hookNumberUnit(undo,obj,key,wrap,path);
  const desc=Object.getOwnPropertyDescriptor(ctx.Intl.Collator.prototype,"compare");
  const copies=new Set(), words=new Set(domain);
  let live, source, done=0, prior=domain;
  const compare=(state,first,args,result)=>{
    assert.equal(state,live,path);
    assert.equal(args.length,2,path);
    assert.ok(words.has(args[0])&&words.has(args[1]),path);
    if (first) {
      assert.equal(state.second,0,path);
      state.first++;
    } else {
      assert.ok(state.first>0,path);
      state.second++;
    }
    assert.equal(number(result,path),number(Reflect.apply(state.native,undefined,args),path),path);
    return result;
  };
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args,newTarget) {
      assert.equal(newTarget,ctx.Intl.Collator,path);
      assert.equal(live,undefined,path);
      const [tags,options]=roster[done];
      assert.equal(args.length,2,path);
      const [loc,opt]=args;
      assert.equal(loc,ctx.locales[Math.floor(done/3)],path);
      assert.equal(opt,ctx.options[done%3],path);
      assert.deepEqual(loc===undefined?undefined:Array.from(loc),tags,path);
      assert.deepEqual(opt===undefined?undefined:{...opt},options,path);
      if (source===undefined) source=ctx.strings;
      assert.equal(Object.getPrototypeOf(source),ctx.Array.prototype,path);
      assert.equal(ctx.strings,source,path);
      assert.deepEqual(Array.from(source),prior,path);
      const instance=Reflect.construct(fn,args,newTarget);
      live={instance,loc,opt,gets:0,first:0,second:0};
      return instance;
    }});
    const proto=ctx.Intl.Collator.prototype;
    Object.defineProperty(proto,"compare",{...desc,get:new Proxy(desc.get,{
      apply(fn,self,args) {
        const state=live;
        assert.equal(self,state.instance,path);
        assert.equal(args.length,0,path);
        const native=Reflect.apply(fn,self,args);
        if (state.gets++===0) {
          state.native=native;
          state.bound=new Proxy(native,{apply(target,receiver,args) {
            const first=path===local||receiver===state.instance;
            assert.equal(receiver,path===bound&&first?state.instance:undefined,path);
            return compare(state,first,args,Reflect.apply(target,receiver,args));
          }});
        }
        assert.equal(state.native,native,path);
        return state.bound;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",desc));
    if (path===local) hook(ctx.String.prototype,"localeCompare",{apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(args[1],live.loc,path);
      assert.equal(args[2],live.opt,path);
      return compare(live,false,[self,args[0]],Reflect.apply(fn,self,args));
    }});
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      const [sorted,copy,message]=args;
      assert.equal(sorted,source,path);
      assert.equal(Object.getPrototypeOf(copy),ctx.Array.prototype,path);
      assert.notEqual(copy,source,path);
      assert.ok(!copies.has(copy),path);
      copies.add(copy);
      assert.ok(live.first>0&&live.second>0,path);
      assert.equal(live.gets,path===local?1:1+live.first,path);
      const expected=stable(prior,live.native);
      assert.deepEqual(Array.from(copy),expected,path);
      assert.deepEqual(Array.from(sorted),expected,path);
      assert.equal(message,"(Testing with locales "+live.loc+"; options "+
        JSON.stringify(live.opt)+".)",path);
      const result=Reflect.apply(fn,self,args);
      prior=expected;
      live=undefined;
      done++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(live,undefined,path);
    assert.equal(done,roster.length,path);
    return done;
  } finally {
    for (const restore of undo) restore();
  }
}
