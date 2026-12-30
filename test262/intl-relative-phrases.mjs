// Two sign treatments of PartitionRelativeTimePattern. Neither
// interpretation is inferred by splitting the output of format().
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { isDeepStrictEqual } from "node:util";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const prefix="test/intl402/RelativeTimeFormat/prototype/";
const features=["Intl.RelativeTimeFormat"];
const hashes=new Map([
  ["format/en-us-numeric-always.js","7537769bbb879e07f15779c7b19f594f0cb3c40b2a91f38c223e4d8d503c4f7f"],
  ["format/en-us-numeric-auto.js","080300d6c3ee5aab6da717a9af019aec670af23ca5d84272a965a5dcb1db3900"],
  ["format/en-us-style-short.js","d3268eeff6f92cb2fe438c9a3204f6d9bfaf2758410284d31011a9fb786effbc"],
  ["format/pl-pl-style-long.js","0cb5c158924c843c31ebf6585dd8f435cd1554b0dcb3ac36cce9f105858b46dc"],
  ["format/pl-pl-style-narrow.js","cfbfca69594912dae5a0807a367a0339f9580a788e4e3d1e2f7d0ed8ff11b219"],
  ["format/pl-pl-style-short.js","d41a6bdf9c4d7f2521c4681ad33d2e1ab5170d359dd9acdc2854029b2e3ca236"],
  ["formatToParts/en-us-numeric-always.js","5272b651c3386b5680d5970fccdc59142a91709b3a6569a17d2f60698c1c1c0d"],
  ["formatToParts/en-us-numeric-auto.js","c79b78d7a9b59b0e705c8e994e8e9c72951728acec48a87e3e637810682c10f2"],
  ["formatToParts/en-us-style-short.js","058a602273c9b9d6a41ba9ef6b3988b41879eef6d5fecdaddd75d9fb4c072372"],
  ["formatToParts/pl-pl-style-long.js","5cc4003660d3e5319b7a79e041a6262f92b8630d7e9e1ed05c04e83772e818f5"],
  ["formatToParts/pl-pl-style-narrow.js","d323211b9db0368a48fa210bcbcb5321c84328b6f42e6f39c3182f9d4ba7c5c4"],
  ["formatToParts/pl-pl-style-short.js","030b65eedd81208f61ca119e9b45e00a897fbf213b6e5b9be83a506bf23b8339"],
]);

const units=["second","minute","hour","day","week","month","quarter","year"];
const times=[1000,10,2,1,0,-0,-1,-2,-10,-1000];
const styles=new Map([
  ["en-us-numeric-always.js",["en-US","long","always"]],
  ["en-us-numeric-auto.js",["en-US","long","auto"]],
  ["en-us-style-short.js",["en-US","short","always"]],
  ["pl-pl-style-long.js",["pl-PL","long","always"]],
  ["pl-pl-style-narrow.js",["pl-PL","narrow","always"]],
  ["pl-pl-style-short.js",["pl-PL","short","always"]]
]);

function plan(path) {
  assert.ok(path.startsWith(prefix),path);
  const key=path.slice(prefix.length);
  assert.ok(hashes.has(key),path);
  const [method,kind]=key.split("/");
  const [locale,style,numeric]=styles.get(kind);
  return {method,locale,style,numeric,hash:hashes.get(key),parts:method==="formatToParts",path};
}

export function relativePhrasesMetadata(row,profile="intlRelativePhrases") {
  const {path}=row, p=plan(path);
  assert.equal(profile,"intlRelativePhrases",path);
  assert.equal(row.sha256,p.hash,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// The inflected noun for the restricted positive magnitudes. These
// data are shared between future and past. Polish's other row is used
// only for the fractional argument.
const englishShort=["sec.","min.","hr.",["day","days"],"wk.","mo.",["qtr.","qtrs."],"yr."];
const long=[
  ["sekundę","sekundy","sekund","sekundy"], ["minutę","minuty","minut","minuty"],
  ["godzinę","godziny","godzin","godziny"], ["dzień","dni","dni","dnia"],
  ["tydzień","tygodnie","tygodni","tygodnia"], ["miesiąc","miesiące","miesięcy","miesiąca"],
  ["kwartał","kwartały","kwartałów","kwartału"], ["rok","lata","lat","roku"]
];
const short=["sek.","min","godz.",long[3],["tydz.","tyg.","tyg.","tyg."],"mies.","kw.",long[7]];
const narrow=["s","min","g.",...short.slice(3)];

function label(p,i,n) {
  if (p.locale==="en-US") {
    if (p.style==="long") return units[i]+(n===1?"":"s");
    const x=englishShort[i];
    return typeof x==="string"?x:x[Number(n!==1)];
  }
  const x=({short,long,narrow})[p.style][i];
  return typeof x==="string"?x:x[!Number.isInteger(n)?3:n===1?0:n===2?1:2];
}

function automatic(p,i,q) {
  if (p.numeric!=="auto" || Math.abs(q)>1) return;
  if (i===3) return ["yesterday","today","tomorrow"][q+1];
  if (q===0) return i===0?"now":"this "+units[i];
  if (i>=4) return (q===1?"next ":"last ")+units[i];
}

function literal(value) {return {type:"literal",value};}
function phrases(p,nf,signed,i,q) {
  const selected=automatic(p,i,q);
  if (selected!==undefined) return [literal(selected)];
  const digits=Array.from(nf.formatToParts(signed?(q===0?0:q):Math.abs(q)),
    ({type,value})=>({type,value,unit:units[i]}));
  const pl=p.locale==="pl-PL", noun=label(p,i,Math.abs(q));
  if (q < 0 || Object.is(q,-0))
    return [...digits,literal(" "+noun+(pl?" temu":" ago"))];
  return [literal(pl?"za ":"in "),...digits,literal(" "+noun)];
}
function project(p,parts) {
  return p.parts ? parts : parts.map(x=>x.value).join("");
}

// Distinguish the exact first failing assertion under the signed
// interpretation from failures of the original unmodified program.
export function relativePhrasesDelta(path) {
  const p=plan(path);
  const noun=label(p,0,1);
  const expected="1 "+noun+(p.locale==="pl-PL"?" temu":" ago");
  return {call:7,unit:"second",value:-1,
    asserted:p.parts?"length":"value",
    signed:p.parts?3:"-"+expected, magnitude:p.parts?2:expected};
}

function schedule(ctx,p) {
  const nf=new ctx.Intl.NumberFormat(p.locale);
  const ro=nf.resolvedOptions();
  assert.equal(ro.signDisplay,"auto",p.path);
  assert.equal(ro.numberingSystem,"latn",p.path);
  assert.equal(ro.maximumFractionDigits,3,p.path);
  assert.equal(nf.format(1000),p.locale==="en-US"?"1,000":"1000",p.path);
  assert.equal(nf.format(123456.78),p.locale==="en-US"?"123,456.78":"123\u00a0456,78",p.path);
  const entries=[];
  for (const [i,u] of units.entries()) for (const q of p.parts?[...times,123456.78]:times) {
    const signed=project(p,phrases(p,nf,true,i,q));
    const magnitude=project(p,phrases(p,nf,false,i,q));
    entries.push({u,q,signed,magnitude});
  }
  const index=entries.findIndex(x=>!isDeepStrictEqual(x.signed,x.magnitude));
  const delta=relativePhrasesDelta(p.path);
  assert.equal(index+1,delta.call,p.path);
  const first=entries[index];
  assert.equal(first.u,delta.unit,p.path);
  assert.equal(first.q,delta.value,p.path);
  for(const policy of ["signed","magnitude"])
    assert.equal(p.parts?first[policy].length:first[policy],delta[policy],p.path);
  if (p.parts) assert.deepEqual(first.signed[0],{type:"minusSign",value:"-",unit:"second"},p.path);
  return entries;
}

function monitor(ctx,script,p) {
  const want=schedule(ctx,p), {path}=p;
  const slot=Object.getOwnPropertyDescriptor(ctx.Intl,"RelativeTimeFormat");
  const proto=slot.value.prototype;
  const method=Object.getOwnPropertyDescriptor(proto,p.method);
  const same=Object.getOwnPropertyDescriptor(ctx.assert,"sameValue");
  const seen=new Set();
  let made, calls=0, seenAssertions=0;
  const pending=[["function","function",p.method+" should be supported"]];
  const ctor=new Proxy(slot.value,{
    construct(fn,args,target) {
      assert.equal(target,ctor,path);
      assert.equal(made,undefined,path);
      assert.equal(args[0],p.locale,path);
      const change=p.style!=="long" || p.locale==="pl-PL" || p.numeric==="auto";
      assert.equal(args.length,change?2:1,path);
      if (change)
        assert.deepEqual({...args[1]},p.numeric==="auto"?{numeric:"auto"}:{style:p.style},path);
      made=Reflect.construct(fn,args,fn);
      const {locale,style,numeric,numberingSystem}=made.resolvedOptions();
      assert.deepEqual([locale,style,numeric,numberingSystem],[p.locale,p.style,p.numeric,"latn"],path);
      return made;
    }
  });
  function fresh(v,prototype) {
    assert.ok(!seen.has(v),path);
    seen.add(v);
    assert.equal(Object.getPrototypeOf(v),prototype,path);
  }
  const invoke=new Proxy(method.value,{
    apply(fn,self,args) {
      assert.equal(self,made,path);
      assert.equal(pending.length,0,path);
      assert.ok(calls<want.length,path);
      const {q,u,magnitude}=want[calls++];
      assert.deepEqual(Array.from(args),[q,u],path);
      const value=Reflect.apply(fn,self,args);
      if (p.parts) {
        fresh(value,ctx.Array.prototype);
        assert.ok(Array.isArray(value),path);
        const msg="formatToParts("+(Object.is(q,-0)?"-0":String(q))+", "+u+")";
        assert.equal(value.length,magnitude.length,path);
        pending.push([magnitude.length,magnitude.length,msg+": length"]);
        for(const [i,part] of magnitude.entries()) {
          fresh(value[i],ctx.Object.prototype);
          assert.deepEqual({...value[i]},part,path);
          for (const field of ["type","value","unit"])
            pending.push([part[field],part[field],msg+": parts["+i+"]."+field]);
        }
      } else {
        assert.equal(value,magnitude,path);
        pending.push([magnitude,magnitude]);
      }
      return value;
    }
  });
  const assertion=new Proxy(same.value,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(made && pending.length>0,path);
      const next=pending.shift();
      assert.deepEqual(Array.from(args),next,path);
      seenAssertions++;
      return Reflect.apply(fn,self,args);
    }
  });
  try {
    Object.defineProperty(ctx.Intl,"RelativeTimeFormat",{...slot,value:ctor});
    Object.defineProperty(proto,p.method,{...method,value:invoke});
    Object.defineProperty(ctx.assert,"sameValue",{...same,value:assertion});
    assert.equal(script.runInContext(ctx,{timeout:2600}),undefined,path);
    assert.equal(calls,p.parts?88:80,path);
    assert.equal(pending.length,0,path);
    assert.ok(seenAssertions>calls,path);
  } finally {
    Object.defineProperty(ctx.assert,"sameValue",same);
    Object.defineProperty(proto,p.method,method);
    Object.defineProperty(ctx.Intl,"RelativeTimeFormat",slot);
  }
}

export function observeRelativePhrases(row,source,harness,mode) {
  relativePhrasesMetadata(row);
  const {path}=row;
  const p=plan(path);
  assert.equal(sha256(source),p.hash,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  assert.equal(script.runInContext(fresh(),{timeout:1800}),undefined,path);
  monitor(fresh(),script,p);
  return 1;
}
