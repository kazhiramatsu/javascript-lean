import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {monitorSegments} from "./intl-segment-walk.mjs";

const files=new Map([
  ["test/intl402/Segmenter/prototype/segment/containing/iswordlike.js","1428d7e8d167cd338ed6f393641f71123d577252272a636813ad4f488007eac0"],
  ["test/intl402/Segmenter/prototype/segment/containing/word-iswordlike.js","a57e8f9b7621a590a3853668bbf318288ba95472403444280bfdc70dbb12cc3b"],
  ["test/intl402/Segmenter/prototype/segment/segment-grapheme-iterable.js","3e7c4ed13c89772549ab6b8540c01dfb4967ea98fe6d53db231f32d456d0d274"],
  ["test/intl402/Segmenter/prototype/segment/segment-sentence-iterable.js","e7b76c90094a798d8ec3875c6b01ab06de5fd12b090619a61cfa75d831702dd9"],
  ["test/intl402/Segmenter/prototype/segment/segment-word-iterable.js","48ccf8291a1d7097022494a4426e9e3152db0deac41d84b6906c3cb3a1dccb71"]
]);
function configuration(path) {
  assert.ok(files.has(path),path);
  const iter=/-iterable\.js$/.test(path);
  const modes=iter?[path.match(/segment-(\w+)-iterable/)[1]]:
    path.endsWith("/word-iswordlike.js")?["word"]:[undefined,"grapheme","sentence"];
  return {iter,modes,rows:iter?16:14};
}
export const intlSegmentFieldsSite=path=>files.has(path);
export function intlSegmentFieldsCount(path) {
  const {modes,rows}=configuration(path);
  return rows*modes.length;
}
export function intlSegmentFieldsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlSegmentFields",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Segmenter"],["compareArray.js"],
      ["assert.js","sta.js","compareArray.js"],["sloppy","strict"]],path);
}

export function traceIntlSegmentFields(ctx,script,path) {
  const {modes,rows,iter}=configuration(path);
  const undo=[], inputs=[], pending=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let current, ctors=0, sources=0, yielded=0, ended=0, comparisons=0;
  const same=(...args)=>pending.push(["sameValue",args]);
  function names() {
    const keys=["segment","index","input"];
    if(current.option==="word") keys.push("isWordLike");
    pending.push(["compareArray",[keys,keys]]);
  }
  function ready() { assert.equal(pending.length,0,path); }
  function exhausted() {
    ready();
    if(!current) return;
    if(iter) assert.equal(current.done,true,path);
    else assert.equal(current.n,current.input.length,path);
  }
  try {
    const finish=monitorSegments(ctx,path,hook,{
      create(i,args,granularity) {
        exhausted();
        assert.equal(i,ctors++,path);
        assert.ok(i<modes.length,path);
        assert.equal(sources,i*rows,path);
        assert.equal(args.length,2,path);
        const [locales,opts]=args;
        if(iter) {
          assert.ok(ctx.Array.isArray(locales),path);
          assert.equal(locales.length,0,path);
        } else assert.equal(locales,undefined,path);
        assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(opts),["granularity"],path);
        assert.equal(Object.getOwnPropertyDescriptor(opts,"granularity").value,modes[i],path);
        assert.equal(granularity,modes[i]??"grapheme",path);
      },
      source(i,id,input) {
        exhausted();
        assert.equal(id,sources++,path);
        assert.equal(i,Math.floor(id/rows),path);
        assert.equal(i,ctors-1,path);
        assert.ok(input.length>0,path);
        if(i===0) inputs.push(input);
        else assert.equal(input,inputs[id%rows],path);
        current={id,option:modes[i],input,n:0,joined:"",opened:false,done:false};
      },
      open(id,j) {
        ready();
        assert.ok(iter&&!current.opened,path);
        assert.deepEqual([id,j],[current.id,current.id],path);
        current.opened=true;
      },
      yield(j,v) {
        ready();
        assert.ok(iter&&current.opened&&!current.done,path);
        assert.equal(j,current.id,path);
        const {input}=current;
        const word=current.option==="word";
        same("string",typeof v.segment);
        same(true,v.segment.length>0,"length > 0");
        same("number",typeof v.index);
        same(true,v.index>=0,"index >= 0");
        same(true,v.index<input.length,"index < input.length");
        same("string",typeof v.input);
        same(input,v.input);
        if(word) same("boolean",typeof v.isWordLike);
        else same(undefined,v.isWordLike);
        same(word,Object.hasOwn(v,"isWordLike"));
        same(input.slice(v.index,v.index+v.segment.length),v.segment);
        names();
        current.joined+=v.segment;
        yielded++;
      },
      end(j) {
        ready();
        assert.ok(iter&&current.opened&&!current.done,path);
        assert.equal(j,current.id,path);
        current.done=true;
        ended++;
        same(current.input,current.joined);
      },
      lookup(id,n,v) {
        ready();
        assert.ok(!iter,path);
        assert.equal(id,current.id,path);
        assert.equal(n,current.n++,path);
        const {option,input}=current;
        const msg="granularity: "+option+" input: "+input+" containing("+n+") ";
        const word=option==="word";
        same(true,v.index>=0,msg+"index >= 0");
        same(true,v.index<input.length,msg+(word?"index < "+input.length:"index"));
        same("string",typeof v.input,msg+"input");
        if(word) same("boolean",typeof v.isWordLike,msg+"isWordLike should be boolean");
        else same(undefined,v.isWordLike,msg+"isWordLike should be undefined");
        names();
        yielded++;
      }
    });
    for(const name of ["sameValue","compareArray"]) {
      hook(ctx.assert,name,{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        const expected=pending.shift();
        assert.ok(expected,path);
        assert.equal(expected[0],name,path);
        let actual=Array.from(args);
        if(name==="compareArray") {
          comparisons++;
          actual=actual.map(a=>{
            assert.ok(ctx.Array.isArray(a),path);
            return Array.from(a);
          });
        }
        assert.deepEqual(actual,expected[1],path);
        return Reflect.apply(fn,self,args);
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    exhausted();
    assert.equal(finish(),yielded+ended,path);
    assert.equal(ctors,modes.length,path);
    assert.equal(sources,intlSegmentFieldsCount(path),path);
    assert.equal(ended,iter?sources:0,path);
    assert.ok(yielded>=sources,path);
    assert.equal(comparisons,yielded,path);
    return sources;
  } finally {
    for(const restore of undo) restore();
  }
}
