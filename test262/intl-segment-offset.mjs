import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {monitorSegments,segmenterLocale} from "./intl-segment-walk.mjs";

const files=new Map([
  ["test/intl402/Segmenter/prototype/segment/containing/zero-index.js","0054e10d43e13a1732361d755da6e6fcb770ef20850709a8230d95f24646f7b8"],
  ["test/intl402/Segmenter/prototype/segment/containing/one-index.js","52303a45cf8390e6da36d6e33656150f2666668f64b40c4c38b09f1674c95e5a"]
]);
const one=path=>path.endsWith("/one-index.js");
const modes=[undefined,"grapheme","word","sentence"];
const argumentKinds=["toString","valueOf",Symbol.toPrimitive];
const ones=[1,1.49,1.49,1.49,"1.49","14.9E-1","14.9e-1",true];
const zeros=[0,-0,NaN,0.49,-0.49,null,undefined,false,"\ud800\udc00","\ud800","\udc00","a","g","\u00dd",
  "0","+0","-0","0.49","+0.49","-0.49","4.9e-1","-4.9e-1","4.9E-1","-4.9E-1"];

export const intlSegmentOffsetSite=path=>files.has(path);
export const intlSegmentOffsetProfile=path=>files.has(path)?
  (one(path)?"intlSegmentOffsetOne":"intlSegmentOffset"):undefined;
export const intlSegmentOffsetCount=path=>one(path)?44:108;
export function intlSegmentOffsetMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,intlSegmentOffsetProfile(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
export function preflightIntlSegmentOffset(ctx,path) {
  assert.ok(files.has(path),path);
  if(one(path)) {
    for(const granularity of modes) {
      const ctor=new ctx.Intl.Segmenter(undefined,{granularity});
      assert.equal(segmenterLocale(ctor,path),granularity??"grapheme",path);
      const widths=Array.from(ctor.segment("a c"),e=>e.segment.length);
      assert.deepEqual(widths,granularity==="sentence"?[3]:[1,1,1],path);
    }
  }
  return intlSegmentOffsetCount(path);
}

export function traceIntlSegmentOffset(ctx,script,path) {
  const n=preflightIntlSegmentOffset(ctx,path), second=one(path);
  const raw=second?ones:zeros, width=raw.length+3;
  const text=second?"a c":"a b c";
  const undo=[],pending=[],objects=[];
  const returned=second?["1",1,1]:["-0.1",0.1,-0.1];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const unexpected=()=>assert.fail(path);
  let active,ctors=0,count=0,sources=0,calls=0;
  function idle() {
    assert.equal(pending.length,0,path);
    assert.equal(active,undefined,path);
  }
  function method(index,x) {
    if(sources===1) {
      assert.ok(!objects.includes(x),path);
      objects.push(x);
      const key=argumentKinds[index];
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(x),[key],path);
      hook(x,key,{apply(fn,self,args) {
        assert.ok(active,path);
        assert.equal(self,x,path);
        assert.equal(active.arg,x,path);
        assert.equal(active.slot,index,path);
        const hint=active.waiting?"number":"default";
        assert.ok(active.waiting||second,path);
        assert.equal(active.converted,active.waiting?0:1,path);
        assert.deepEqual(Array.from(args),key===Symbol.toPrimitive?[hint]:[],path);
        active.converted++;
        calls++;
        const y=Reflect.apply(fn,self,args);
        assert.equal(y,returned[index],path);
        return y;
      }});
    }
    assert.equal(x,objects[index],path);
  }
  try {
    const finish=monitorSegments(ctx,path,hook,{
      create(i,args,g) {
        idle();
        assert.equal(i,ctors++,path);
        assert.ok(i<4,path);
        assert.equal(i,sources,path);
        assert.equal(count,i*width,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],undefined,path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["granularity"],path);
        assert.equal(Object.getOwnPropertyDescriptor(args[1],"granularity").value,modes[i],path);
        assert.equal(g,modes[i]??"grapheme",path);
      },
      source(i,id,input) {
        idle();
        assert.equal(i,ctors-1,path);
        assert.equal(i,id,path);
        assert.equal(id,sources++,path);
        assert.equal(input,text,path);
      },
      open:unexpected,yield:unexpected,end:unexpected,
      index(id,arg) {
        idle();
        assert.equal(id,sources-1,path);
        assert.equal(id,Math.floor(count/width),path);
        const at=count%width, slot=at-raw.length;
        active={id,arg,slot,converted:0,waiting:true};
        if(slot<0) assert.ok(Object.is(arg,raw[at]),path+" argument "+at);
        else method(slot,arg);
        return second?1:0;
      },
      lookup(id,offset,v) {
        assert.equal(id,active.id,path);
        assert.ok(active.waiting,path);
        assert.equal(active.converted,Number(active.slot>=0),path);
        active.waiting=false;
        if(second) {
          const sentence=modes[id]==="sentence";
          const msg="granularity: "+modes[id]+" index: "+
            (active.slot>=0?"1":String(raw[count%width]));
          pending.push([sentence?0:1,v.index,msg+" index"],
            [sentence?text:" ",v.segment,msg+" segment"],[text,v.input,msg+" input"]);
        } else pending.push([0,v.index],[text,v.input]);
        count++;
      }
    });
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(active&&!active.waiting,path);
      assert.equal(active.converted,active.slot>=0?(second?2:1):0,path);
      assert.deepEqual(Array.from(args),pending.shift(),path);
      if(!pending.length) active=undefined;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    idle();
    assert.equal(finish(),n,path);
    assert.deepEqual([ctors,sources,count,calls,objects.length],[4,4,n,second?24:12,3],path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
