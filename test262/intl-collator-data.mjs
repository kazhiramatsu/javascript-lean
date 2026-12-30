import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Collator/prototype/compare/non-normative-basic.js","8e8d84f12e33d36ecf6c165649db5ee5c3673df872065dcb1469efc8476f4e55"],
  ["test/intl402/Collator/prototype/compare/non-normative-phonebook.js","d1d3bdcdb5d24a0363ff731d966cd79e5928eee019051bf6b115380005d1a3e7"],
  ["test/intl402/Collator/usage-de.js","804f0251207d70f71615d9246c663449bdfb1b26ed72be2c0e948d90b75c95fe"]
];
const paths=new Map(entries);
const [[basic],[phone],[usage]]=entries;
export const intlCollatorDataSite=path=>paths.has(path);
export function intlCollatorDataProfile(path) {
  if (path===basic) return "intlCollatorData";
  if (path===phone) return "intlCollatorDataPhone";
  if (path===usage) return "intlCollatorDataUsage";
}
export function intlCollatorDataMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorDataProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],
      ["sloppy","strict"]],path);
}

const latin="ACEHJLNVXZbdfgikmwy".split("");
const german=["A","Ab","Af","b","od","off","Ä","ö"];
const search=["AE","Ä"];
const languages=["de","en","es","fr","it"];
const telephone=["de-DE-u-co-phonebk","de-u-co-phonebk"];

function plan(path) {
  assert.ok(paths.has(path),path);
  if (path===basic) return languages.map(tag=>({loc:[tag],
    opts:{sensitivity:"variant",localeMatcher:"lookup"},domain:latin,key:"latin"}));
  if (path===phone) return [{loc:telephone,opts:{localeMatcher:"lookup"},domain:german,key:"phone"}];
  return ["sort","search"].map(kind=>({loc:"de",opts:{usage:kind},domain:search,
    key:kind==="sort"?"german":"search"}));
}

function weight(key,x) {
  let out="";
  for (const s of x) {
    if (s==="Ä"||s==="ö") {
      if (key==="latin") out+=s;
      else out+=(s==="Ä"?"a":"o")+
        (key==="german"?"":key==="secondary"?"e\u0308":"e");
    } else out+=s>="A"&&s<="Z"?s.toLowerCase():s;
  }
  return out;
}
function weak(key,x,y) {
  const a=weight(key,x), b=weight(key,y);
  return a<b?-1:a>b?1:0;
}
function sign(x,path) {
  assert.ok(typeof x==="number"&&!Number.isNaN(x),path);
  return x<0?-1:x>0?1:0;
}

export function preflightIntlCollatorData(ctx,path) {
  const calls=plan(path);
  if (path===basic) {
    const matched=ctx.Intl.Collator.supportedLocalesOf(languages,{localeMatcher:"lookup"});
    assert.deepEqual(Array.from(matched),languages,path);
  }
  let pairs=0;
  for (const {loc,opts,domain,key} of calls) {
    const c=new ctx.Intl.Collator(loc,opts);
    if (path===phone) assert.ok(telephone.includes(c.resolvedOptions().locale),path);
    let active=key;
    if (active==="search") active=c.compare("AE","Ä")===0?"phone":"secondary";
    for (const a of domain) for (const b of domain) {
      assert.equal(sign(c.compare(a,b),path),weak(active,a,b),path+" "+a+" "+b);
      pairs++;
    }
  }
  assert.equal(pairs,path===basic?1805:path===phone?64:8,path);
  return calls.length;
}

export function traceIntlCollatorData(ctx,script,path) {
  const calls=plan(path);
  const wanted=calls.length;
  const undo=[],instances=new Set(),seen=new Set();
  const ctor=ctx.Intl.Collator;
  const proto=ctor.prototype;
  const getter=Object.getOwnPropertyDescriptor(proto,"compare");
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let supported=path!==basic, state, done=0;
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args,newTarget) {
      assert.equal(state,undefined,path);
      assert.equal(supported,true,path);
      const request=calls.shift();
      assert.ok(request,path);
      assert.equal(newTarget,ctx.Intl.Collator,path);
      assert.equal(args.length,2,path);
      const [loc,opts]=args;
      if (Array.isArray(request.loc)) {
        assert.equal(Object.getPrototypeOf(loc),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(loc),request.loc,path);
      } else assert.equal(loc,request.loc,path);
      assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
      assert.deepEqual({...opts},request.opts,path);
      const obj=Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(obj),proto,path);
      assert.ok(!instances.has(obj),path);
      instances.add(obj);
      state={...request,obj,phase:path===phone?"resolve":"get",n:0};
      return obj;
    }});
    if (path===basic) hook(ctor,"supportedLocalesOf",{apply(fn,self,args) {
      assert.equal(supported,false,path);
      assert.equal(self,ctx.Intl.Collator,path);
      assert.equal(args.length,2,path);
      assert.deepEqual(Array.from(args[0]),languages,path);
      assert.deepEqual({...args[1]},{localeMatcher:"lookup"},path);
      const result=Reflect.apply(fn,self,args);
      assert.notEqual(result,args[0],path);
      assert.deepEqual(Array.from(result),languages,path);
      supported=true;
      return result;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(state.phase,"resolve",path);
      assert.equal(self,state.obj,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.ok(telephone.includes(result.locale),path);
      state.phase="get";
      return result;
    }});
    Object.defineProperty(proto,"compare",{...getter,get:new Proxy(getter.get,{
      apply(fn,self,args) {
        assert.equal(state.phase,"get",path);
        assert.equal(self,state.obj,path);
        assert.equal(args.length,0,path);
        state.phase="sort";
        const native=Reflect.apply(fn,self,args);
        const current=state;
        if (state.key==="search") state.key=native("AE","Ä")===0?"phone":"secondary";
        return new Proxy(native,{apply(compare,receiver,pair) {
          assert.equal(state,current,path);
          assert.equal(state.phase,"sort",path);
          assert.equal(receiver,undefined,path);
          assert.equal(pair.length,2,path);
          const [a,b]=pair;
          assert.ok(state.domain.includes(a)&&state.domain.includes(b),path);
          const out=Reflect.apply(compare,receiver,pair);
          assert.equal(sign(out,path),weak(state.key,a,b),path);
          state.n++;
          return out;
        }});
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",getter));
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      assert.equal(state.phase,"sort",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,path===usage?3:2,path);
      if (path===usage) assert.equal(args[2],state.opts.usage,path);
      assert.ok(state.n>0,path);
      const order=state.domain.slice().sort((a,b)=>weak(state.key,a,b));
      for (const v of [args[0],args[1]]) {
        assert.equal(Object.getPrototypeOf(v),ctx.Array.prototype,path);
        assert.ok(!seen.has(v),path);
        seen.add(v);
        assert.deepEqual(Array.from(v),order,path);
      }
      const result=Reflect.apply(fn,self,args);
      state=undefined;
      done++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3400}),undefined,path);
    assert.equal(state,undefined,path);
    assert.equal(done,wanted,path);
    return done;
  } finally {
    for (const restore of undo) restore();
  }
}
