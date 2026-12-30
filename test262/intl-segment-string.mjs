import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
const files=new Map([
  ["test/intl402/Segmenter/prototype/segment/segment-tostring.js","7f5c759acaef4d4121323e5fbbfa9bb6ec6fea2964f4096bb57e6185bb5440e3"]
]);
const rows=[
  [[],"undefined",""],[[undefined],"undefined",""],[[null],"null",""],
  [[true],"true","true"],[[false],"false","false"],[[12],"12","12"],[[1.23],"1.23","1.23"],
  [[["a","b"]],"a,b","a,b",1],[[{}],"[object Object]","[object Object]",1]
];

export const intlSegmentStringSite=path=>files.has(path);
export const intlSegmentStringCount=path=>files.has(path)?rows.length+1:0;
export function intlSegmentStringMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlSegmentString",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlSegmentString(ctx,path) {
  assert.ok(files.has(path),path);
  const seg=new ctx.Intl.Segmenter("en",{granularity:"word"});
  assert.equal(seg.resolvedOptions().granularity,"word",path);
  for(const [,s,,n=s.length] of rows) {
    // Check the width on the primitive converted string independently of
    // the source coercion. Do not force an internal boundary after it.
    const it=seg.segment(s)[Symbol.iterator]();
    const first=it.next().value;
    assert.deepEqual([first.index,first.segment.length],[0,n],path);
  }
  return intlSegmentStringCount(path);
}

function argumentsEqual(ctx,args,spec,path) {
  assert.equal(args.length,spec.length,path);
  if(!args.length) return;
  const arg=args[0], wanted=spec[0];
  if(Array.isArray(wanted)) {
    assert.equal(Object.getPrototypeOf(arg),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(arg),wanted,path);
  } else if(wanted!==null&&typeof wanted==="object") {
    assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(arg),[],path);
  } else assert.ok(Object.is(arg,wanted),path);
}

export function traceIntlSegmentString(ctx,script,path) {
  const count=preflightIntlSegmentString(ctx,path);
  const seed=new ctx.Intl.Segmenter().segment("");
  const proto=ctx.Intl.Segmenter.prototype;
  const S=Object.getPrototypeOf(seed), I=Object.getPrototypeOf(seed[Symbol.iterator]());
  const undo=[], used=new WeakSet();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function fresh(v,p) {
    assert.equal(Object.getPrototypeOf(v),p,path);
    assert.ok(!used.has(v),path);
    used.add(v);
  }
  let seg,cursor,checked=0,rejecting=false,thrown,accepted=false;
  try {
    hook(ctx.Intl,"Segmenter",{construct(fn,args,newTarget) {
      assert.equal(seg,undefined,path);
      assert.equal(newTarget,ctx.Intl.Segmenter,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["granularity"],path);
      assert.equal(Object.getOwnPropertyDescriptor(args[1],"granularity").value,"word",path);
      seg=Reflect.construct(fn,args,newTarget);
      fresh(seg,proto);
      return seg;
    }});
    hook(proto,"segment",{apply(fn,self,args) {
      assert.equal(self,seg,path);
      assert.equal(cursor,undefined,path);
      if(rejecting) {
        assert.equal(thrown,undefined,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"symbol",path);
        try { Reflect.apply(fn,self,args); }
        catch(error) {
          assert.equal(error.constructor,ctx.TypeError,path);
          thrown=error;
          throw error;
        }
        assert.fail(path);
      }
      const [spec,input,label,width=input.length]=rows[checked];
      argumentsEqual(ctx,args,spec,path);
      const source=Reflect.apply(fn,self,args);
      fresh(source,S);
      cursor={source,input,label,width,position:0,done:false};
      return source;
    }});
    hook(S,Symbol.iterator,{apply(fn,self,args) {
      assert.equal(self,cursor.source,path);
      assert.equal(cursor.iter,undefined,path);
      assert.equal(args.length,0,path);
      cursor.iter=Reflect.apply(fn,self,args);
      fresh(cursor.iter,I);
      return cursor.iter;
    }});
    hook(I,"next",{apply(fn,self,args) {
      assert.equal(self,cursor.iter,path);
      assert.equal(cursor.done,false,path);
      assert.equal(args.length,0,path);
      const out=Reflect.apply(fn,self,args);
      fresh(out,ctx.Object.prototype);
      const {input,position,width}=cursor;
      assert.equal(out.done,position===input.length,path);
      if(out.done) {
        assert.equal(out.value,undefined,path);
        cursor.done=true;
      } else {
        const v=out.value;
        fresh(v,ctx.Object.prototype);
        assert.deepEqual([v.input,v.index,typeof v.isWordLike],[input,position,"boolean"],path);
        assert.ok(v.segment.length>0,path);
        assert.equal(v.segment,input.slice(position,position+v.segment.length),path);
        cursor.position+=v.segment.length;
        if(position===0) {
          assert.equal(v.segment.length,width,path);
          cursor.first=v.segment;
        }
      }
      return out;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.ok(cursor.done,path);
      const expected=cursor.input.slice(0,cursor.width);
      const msg='Expected segment "'+expected+'", found "'+cursor.first+'" for arguments '+cursor.label;
      assert.deepEqual(Array.from(args),[cursor.first,expected,msg],path);
      cursor=undefined;
      checked++;
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(checked,rows.length,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.ok(!accepted&&!rejecting,path);
      rejecting=true;
      const result=Reflect.apply(fn,self,args);
      rejecting=false;
      assert.equal(thrown.constructor,ctx.TypeError,path);
      accepted=true;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(cursor,undefined,path);
    assert.ok(accepted,path);
    assert.equal(checked+1,count,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
