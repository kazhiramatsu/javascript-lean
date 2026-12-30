import assert from "node:assert/strict";
import {displayVisits} from "./intl-display-code.mjs";

const site="test/intl402/DisplayNames/prototype/of/type-language-valid.js";
export const intlDisplayVariantsSite=path=>path===site;

export function intlDisplayVariantsMetadata(row,profile) {
  assert.equal(profile,"intlDisplayVariants",row.path);
  assert.equal(row.path,site);
  assert.equal(row.sha256,"30fffc0b93be6a2532664d9d24d7442f237f151d8c51a0d669789f9f0e07ee52",site);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DisplayNames"],[],["assert.js","sta.js"],["sloppy","strict"]],site);
}

const words={
  languages:["ab","cde","zzzzzzzz"],
  scripts:["abcd",""],
  regions:["ab","123",""],
  variants:["abcde","fghijklm","12345","1nopq","12345678","a2345678","1abc","2345","6d7e",""]
};

function requests() {
  const out=[];
  for(const l of words.languages) for(const s of words.scripts) for(const r of words.regions) {
    for(const [i,v] of words.variants.entries()) {
      const code=[l,s,r,v].filter(Boolean);
      out.push(code.join("-"));
      if(!v) continue;
      for(const [j,extra] of words.variants.entries()) {
        if(!extra || i===j) continue;
        code.push(extra);
        out.push(code.join("-"));
      }
    }
  }
  assert.equal(out.length,1476,site);
  return out;
}

export function traceIntlDisplayVariants(ctx,script,path) {
  assert.equal(path,site);
  const codes=requests();
  const d=Object.getOwnPropertyDescriptor(ctx.assert,"sameValue");
  let count=0;
  try {
    Object.defineProperty(ctx.assert,"sameValue",{...d,value:new Proxy(d.value,{
      apply(fn,self,args) {
        assert.equal(ctx.languageTag,codes[count],path);
        assert.equal(typeof ctx.languageDescription,"string",path);
        assert.ok(ctx.languageDescription.length>0,path);
        assert.equal(args[2],ctx.languageDescription+": "+codes[count],path);
        ++count;
        return Reflect.apply(fn,self,args);
      }
    })});
    const visits=displayVisits(ctx,script,path,{category:"language",success:true,codes});
    assert.equal(count,visits,path);
    for(const [key,expected] of Object.entries(words)) {
      const entries=ctx[key];
      assert.equal(Object.getPrototypeOf(entries),ctx.Array.prototype,path);
      assert.deepEqual(Object.keys(entries),expected.map((_,i)=>String(i)),path);
      assert.deepEqual(Array.from(entries,entry=>entry.subtag),expected,path);
      for(const entry of entries) {
        assert.equal(Object.getPrototypeOf(entry),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(entry),["subtag","description"],path);
        assert.equal(typeof entry.description,"string",path);
        assert.equal(entry.description.length===0,entry.subtag.length===0,path);
      }
    }
    return visits;
  } finally {
    Object.defineProperty(ctx.assert,"sameValue",d);
  }
}
