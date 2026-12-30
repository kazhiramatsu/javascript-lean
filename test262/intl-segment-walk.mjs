import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/Segmenter/prototype/segment/nested-next.js","0a8060fc18d43489fd02b13d926474f900a9f14adb97bedf2739e94c9a41553c"],
  ["test/intl402/Segmenter/prototype/segment/next-inside-next.js","2b74dbe442aab4f792a32d3064b994532ec0bd706cae18d6f2a8296bd6d2a3c9"],
  ["test/intl402/Segmenter/prototype/segment/next-mix-with-containing.js","a795c0376a5ede1945a2c7daca7810580a0e1279802f416ed1fab38a677586f4"]
]);
const mixed=path=>path.endsWith("/next-mix-with-containing.js");
const separate=path=>path.endsWith("/next-inside-next.js");
const texts=path=>mixed(path)?["ABC"]:separate(path)?["ABCD","123"]:["ABCD"];
export const intlSegmentWalkSite=path=>files.has(path);
export const intlSegmentWalkCount=path=>mixed(path)?24:separate(path)?40:25;
export function intlSegmentWalkMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlSegmentWalk",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function fresh(seen,v,proto,path) {
  assert.equal(Object.getPrototypeOf(v),proto,path);
  assert.ok(!seen.has(v),path);
  seen.add(v);
}
function fields(ctx,seen,v,keys,path) {
  fresh(seen,v,ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(v),keys,path);
  for(const k of keys) {
    const d=Object.getOwnPropertyDescriptor(v,k);
    assert.ok("value" in d && d.enumerable && d.writable && d.configurable,path);
  }
}
export function segmenterLocale(segmenter,path) {
  const {locale,granularity}=segmenter.resolvedOptions();
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  assert.ok(["grapheme","word","sentence"].includes(granularity),path);
  return granularity;
}

function data(ctx,seen,{input,word},v,path) {
  const keys=["segment","index","input"];
  if(word) keys.push("isWordLike");
  fields(ctx,seen,v,keys,path);
  assert.equal(v.input,input,path);
  assert.ok(Number.isSafeInteger(v.index)&&v.index>=0&&v.index<input.length,path);
  assert.ok(typeof v.segment==="string"&&v.segment.length>0,path);
  assert.equal(v.segment,input.slice(v.index,v.index+v.segment.length),path);
  assert.equal(typeof v.isWordLike,word?"boolean":"undefined",path);
}

/** Hook only the Segmenter constructor, its segment() method and the two
 * Segments-specific prototypes. In particular no Array iterator or shared
 * Iterator.prototype method is replaced. */
export function monitorSegments(ctx,path,hook,observer) {
  const ctor=ctx.Intl.Segmenter, proto=ctor.prototype;
  const sample=new ctor().segment("");
  const S=Object.getPrototypeOf(sample);
  const I=Object.getPrototypeOf(sample[Symbol.iterator]());
  const seen=new WeakSet(), instances=new WeakMap(), sources=new WeakMap(), cursors=new WeakMap();
  let created=0,assigned=0,opened=0,active=0,events=0;
  hook(ctx.Intl,"Segmenter",{construct(fn,args,newTarget) {
    assert.equal(newTarget,ctx.Intl.Segmenter,path);
    const self=Reflect.construct(fn,args,newTarget);
    fresh(seen,self,proto,path);
    const index=created++, granularity=segmenterLocale(self,path);
    instances.set(self,{index,word:granularity==="word"});
    observer.create(index,Array.from(args),granularity);
    return self;
  }});
  hook(proto,"segment",{apply(fn,self,args) {
    const instance=instances.get(self);
    assert.ok(instance,path);
    assert.equal(args.length,1,path);
    const input=args[0];
    assert.equal(typeof input,"string",path);
    const source=Reflect.apply(fn,self,args);
    fresh(seen,source,S,path);
    const id=assigned++;
    sources.set(source,{id,input,word:instance.word});
    observer.source(instance.index,id,input);
    return source;
  }});
  hook(S,Symbol.iterator,{apply(fn,self,args) {
    const source=sources.get(self);
    assert.ok(source,path);
    assert.equal(args.length,0,path);
    const it=Reflect.apply(fn,self,args), id=opened++;
    fresh(seen,it,I,path);
    cursors.set(it,{id,source,position:0,done:false});
    active++;
    observer.open(source.id,id);
    return it;
  }});
  hook(I,"next",{apply(fn,self,args) {
    const cursor=cursors.get(self);
    assert.ok(cursor&&!cursor.done,path);
    assert.equal(args.length,0,path);
    const step=Reflect.apply(fn,self,args);
    fields(ctx,seen,step,["value","done"],path);
    const {position,source,id}=cursor;
    assert.equal(step.done,position===source.input.length,path);
    events++;
    if(step.done) {
      assert.equal(step.value,undefined,path);
      cursor.done=true;
      active--;
      observer.end(id);
    } else {
      data(ctx,seen,source,step.value,path);
      assert.equal(step.value.index,position,path);
      cursor.position+=step.value.segment.length;
      observer.yield(id,step.value);
    }
    return step;
  }});
  hook(S,"containing",{apply(fn,self,args) {
    const source=sources.get(self);
    assert.ok(source,path);
    assert.equal(args.length,1,path);
    const n=observer.index ? observer.index(source.id,args[0]) : args[0];
    const value=Reflect.apply(fn,self,args);
    assert.ok(Number.isSafeInteger(n)&&n>=0&&n<source.input.length,path);
    data(ctx,seen,source,value,path);
    assert.ok(value.index<=n&&n<value.index+value.segment.length,path);
    events++;
    observer.lookup(source.id,n,value);
    return value;
  }});
  return ()=>{
    assert.equal(active,0,path);
    return events;
  };
}

export function preflightIntlSegmentWalk(ctx,path) {
  assert.ok(files.has(path),path);
  const ctor=new ctx.Intl.Segmenter();
  assert.equal(segmenterLocale(ctor,path),"grapheme",path);
  for(const s of texts(path)) {
    const source=ctor.segment(s);
    let i=0;
    for(const v of source) {
      assert.deepEqual([v.index,v.input,v.segment],[i,s,s[i]],path);
      if(mixed(path)) {
        const a=source.containing(i);
        assert.deepEqual([a.index,a.input,a.segment],[i,s,s[i]],path);
      }
      i++;
    }
    assert.equal(i,s.length,path);
  }
  return intlSegmentWalkCount(path);
}

function expected(path) {
  const inputs=texts(path), trace=[["create",0,[],"grapheme"]];
  inputs.forEach((s,i)=>trace.push(["source",0,i,s]));
  let cursor=0, result="";
  function walk(id,callback) {
    const index=cursor++, s=inputs[id];
    trace.push(["open",id,index]);
    for(let i=0;i<s.length;i++) {
      trace.push(["yield",index,i,s[i]]);
      callback(s[i]);
    }
    trace.push(["end",index]);
  }
  function grid(a,b) {
    walk(a,x=>{
      walk(b,y=>{result+=x+y;});
      result+=":";
    });
  }
  if(mixed(path)) {
    const s=inputs[0];
    for(let i=0;i<s.length;i++) {
      const lookup=when=>{
        const msg="containing("+i+") "+when+" the loop. ";
        trace.push(["lookup",0,i,i,s[i]],["same",s[i],s[i],msg+"segment"],
          ["same",i,i,msg+"index"],["same",s,s,msg+"input"]);
      };
      lookup("before");
      walk(0,x=>{result+=x+":";lookup("inside");});
    }
  } else if(separate(path)) {
    grid(0,1);
    grid(1,0);
  } else grid(0,0);
  trace.push(["same",result,result]);
  return trace;
}

export function traceIntlSegmentWalk(ctx,script,path) {
  const wanted=preflightIntlSegmentWalk(ctx,path);
  const undo=[], trace=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  try {
    const finish=monitorSegments(ctx,path,hook,{
      create:(i,a,g)=>trace.push(["create",i,a,g]),
      source:(i,id,s)=>trace.push(["source",i,id,s]),
      open:(id,j)=>trace.push(["open",id,j]),
      yield:(j,v)=>trace.push(["yield",j,v.index,v.segment]),
      end:j=>trace.push(["end",j]),
      lookup:(id,n,v)=>trace.push(["lookup",id,n,v.index,v.segment]),
    });
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      trace.push(["same",...args]);
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.deepEqual(trace,expected(path),path);
    const count=finish();
    assert.equal(count,wanted,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
