import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {monitorSegments,segmenterLocale} from "./intl-segment-walk.mjs";

const files=new Map([
  ["test/intl402/Segmenter/prototype/segment/containing/breakable-input.js","088aa0881e5e4dc0b818ff2edc7ab469c7364ca6c28618e54bdefb0aa87cd155"],
  ["test/intl402/Segmenter/prototype/segment/containing/unbreakable-input.js","611a811026278f2e374f1c9dce359fd6b09f99aba632a84a1f6c90842e939563"]
]);
const several=path=>path.endsWith("/breakable-input.js");
const hi="\uD800", lo="\uDC00", cluster=hi+lo;
const L="\u1102", V="\u1162", T="\u11a9";
const split=["123 ","a "," a"," "+cluster,cluster+" ",lo+hi,hi+" ",lo+" "," "+hi," "+lo,
  " 台","台 ","\u0301 "];
const unit=["a"," ",cluster,hi,lo,"台","\u0301","a\u0301","ซิ่","𐂰",
  "\u{1F44B}\u{1F3FB}","\u{1F468}\u{1F3FB}\u200D\u{1F9B0}",
  L,V,T,L+V,L+V+T,L+L,L+L+V,L+L+V+T,V+V,V+T,L+V+V,T+T,L+V+T+T];
const samples=path=>several(path)?split:unit;
const modes=path=>several(path)?[undefined,"grapheme","word"]:[undefined,"grapheme","word","sentence"];
export const intlSegmentEdgeSite=path=>files.has(path);
export function intlSegmentEdgeCount(path) {
  assert.ok(files.has(path),path);
  return samples(path).length*modes(path).length;
}
export function intlSegmentEdgeMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlSegmentEdge",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

/** These two witnesses assume the span count only. Do not pin the interior
 * breaks, default locale, Unicode data version, or any word-like flags. */
export function preflightIntlSegmentEdge(ctx,path) {
  const wanted=intlSegmentEdgeCount(path);
  let count=0;
  for(const granularity of modes(path)) {
    const segmenter=new ctx.Intl.Segmenter(undefined,{granularity});
    assert.equal(segmenterLocale(segmenter,path),granularity??"grapheme",path);
    for(const s of samples(path)) {
      const segments=segmenter.segment(s);
      let next=0,size=0;
      for(const entry of segments) {
        assert.deepEqual([entry.index,entry.input],[next,s],path);
        assert.ok(entry.segment.length>0,path);
        assert.equal(entry.segment,s.slice(next,next+entry.segment.length),path);
        next+=entry.segment.length;
        size++;
      }
      assert.equal(next,s.length,path);
      assert.ok(several(path)?size>=2:size===1,[path,granularity,JSON.stringify(s),size].join(" "));
      count++;
    }
  }
  assert.equal(count,wanted,path);
  return count;
}

export function traceIntlSegmentEdge(ctx,script,path) {
  const target=preflightIntlSegmentEdge(ctx,path);
  const undo=[], pending=[], options=modes(path), inputs=samples(path);
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let ctors=0,sources=0,queries=0,remaining=[],option,input;
  const idle=()=>{assert.equal(remaining.length,0,path);assert.equal(pending.length,0,path);};
  const same=(...args)=>pending.push(args);
  const unexpected=()=>assert.fail(path);
  try {
    const finish=monitorSegments(ctx,path,hook,{
      create(i,args,g) {
        idle();
        assert.equal(i,ctors++,path);
        assert.ok(i<options.length,path);
        assert.equal(sources,i*inputs.length,path);
        option=options[i];
        assert.equal(g,option??"grapheme",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],undefined,path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["granularity"],path);
        assert.equal(Object.getOwnPropertyDescriptor(args[1],"granularity").value,option,path);
      },
      source(i,id,s) {
        idle();
        assert.equal(id,sources++,path);
        assert.equal(i,Math.floor(id/inputs.length),path);
        assert.equal(i,ctors-1,path);
        input=inputs[id%inputs.length];
        assert.equal(s,input,path);
        remaining=several(path)?[0,input.length-1]:Array.from({length:input.length},(_,k)=>k);
      },
      open:unexpected,yield:unexpected,end:unexpected,
      lookup(id,n,v) {
        assert.equal(pending.length,0,path);
        assert.equal(id,sources-1,path);
        assert.equal(n,remaining.shift(),path);
        queries++;
        if(!several(path)) {
          same(0,v.index);
          same(input,v.input);
          same(input,v.segment);
          return;
        }
        let title="granularity: "+option+" input: "+input;
        if(n===0) {
          title+=" containing(0) ";
          same(0,v.index,title+"index");
          same(input,v.input,title+"input");
          same(false,v.segment===input,title+"segment");
        } else {
          title+=" containing("+n+")  ";
          same(true,v.index>0,title+"index > 0");
          same(true,v.index<input.length,title+"index");
          same(input,v.input,title+"input");
          same(false,v.segment===input,title+"segment");
        }
      },
    });
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),pending.shift(),path);
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    idle();
    assert.equal(finish(),queries,path);
    assert.equal(ctors,options.length,path);
    assert.equal(sources,target,path);
    assert.equal(queries,options.length*inputs.reduce((n,s)=>n+(several(path)?2:s.length),0),path);
    return sources;
  } finally {
    for(const restore of undo) restore();
  }
}
