import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const path="test/built-ins/Uint8Array/prototype/setFromBase64/trailing-garbage.js";
const digest="a71b45ce1744bcc73f624aee88c8a5ca4b2948cb0dabc71c1286b0ab5bbf219e";
export const uint8LimitMessage="Found a character that cannot be part of a valid base64 string.";
const modes=["loose","strict","stop-before-partial"];
const bytes=[0x69,0xa6,0x9a], zeros=[0,0,0];
// This is the observed failing (suffix, option) pair, independent of Script mode.
// Reject a changed failure site even if a later attempt throws the same error.
const last={input:"aaaa#",mode:"loose",written:bytes};
const rows=Array.from({length:9},(_,n)=>"a".repeat(n)+"#")
  .flatMap((s,n)=>modes.map(mode=>({s,mode,bad:n<4})));
const stop=rows.findIndex(r=>r.s===last.input && r.mode===last.mode);
assert.ok(stop>=12 && stop<27);

export const uint8LimitPaths=Object.freeze([path]);
export const uint8LimitDifference=file=>file===path;

export function validateUint8LimitDifference(row,profile) {
  assert.equal(profile,"uint8Limit",row.path);
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.features,row.modes,row.harness],
    ["positive",null,[],[],["uint8array-base64","TypedArray"],["sloppy","strict"],["assert.js","sta.js"]],path);
}

function realm(harness) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const [name,required] of scripts) {
    const source=harness.get(name);
    assert.equal(typeof source,"string",name);
    assert.equal(sha256(source),required,name);
    new Script(source,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

function result(value,ctx) {
  assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(value),["read","written"],path);
  for (const [prop,count] of [["read",4],["written",3]]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,prop),
      {value:count,configurable:true,writable:true,enumerable:true},path);
  }
}

function contents(ctx,view,expected) {
  assert.equal(view,ctx.u8,path);
  assert.equal(Object.getPrototypeOf(view),ctx.Uint8Array.prototype,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.buffer.byteLength,3,path);
  assert.deepEqual([...view],expected,path);
}

// A normal completion or any different exception fails this comparison.
function original(script,ctx) {
  let caught;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (error) { caught=error; }
  assert.ok(caught instanceof ctx.SyntaxError,"Review changed setFromBase64 result: "+path);
  assert.equal(Object.getPrototypeOf(caught),ctx.SyntaxError.prototype,path);
  assert.equal(caught.constructor,ctx.SyntaxError,path);
  assert.equal(caught.message,uint8LimitMessage,path);
  assert.deepEqual([ctx.invalid,ctx.valid,ctx.lastChunkHandling,[...ctx.u8]],
    ["aaa#",last.input,last.mode,last.written],path);
  if (stop===12) assert.equal(ctx.result,undefined,path);
  else result(ctx.result,ctx);
  contents(ctx,ctx.u8,last.written);
  return caught;
}

function trace(ctx) {
  let calls=0,fill=0,throws=0,checks=0,inside=false,reset=false,buffer,raised,previous;
  const options=new Set(),outputs=new Set(),errors=new Set();
  function watch(holder,key,apply) {
    const d=Object.getOwnPropertyDescriptor(holder,key);
    Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
  }
  function state(view,expected) {
    contents(ctx,view,expected);
    buffer??=view.buffer;
    assert.equal(view.buffer,buffer,path);
  }
  watch(ctx.assert,"throws",(f,self,args)=>{
    const row=rows[calls];
    assert.ok(row.bad && !inside,path);
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.SyntaxError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],'"'+row.s+'" is rejected with lastChunkHandling="'+row.mode+'"',path);
    state(ctx.u8,zeros);
    inside=true;
    const value=Reflect.apply(f,self,args);
    inside=false;
    assert.equal(calls,++throws,path);
    state(ctx.u8,zeros);
    return value;
  });
  watch(ctx.assert,"sameValue",(f,self,args)=>{
    const row=rows[calls-1];
    assert.ok(!row.bad && calls<=stop,path);
    assert.equal(ctx.result,previous,path);
    const i=checks++%5;
    const label=["Read","Write","Index=0","Index=1","Index=2"][i];
    const value=[4,3,...bytes][i];
    assert.equal(self,ctx.assert,path);
    assert.deepEqual([...args],[value,value,label+' for "'+row.s+'" with lastChunkHandling="'+row.mode+'"'],path);
    state(ctx.u8,bytes);
    return Reflect.apply(f,self,args);
  });
  watch(Object.getPrototypeOf(ctx.Uint8Array.prototype),"fill",(f,self,args)=>{
    assert.ok(!inside && !reset && calls===12+fill && calls<=stop,path);
    assert.equal(checks,5*fill,path);
    assert.deepEqual([...args],[0],path);
    state(self,fill ? bytes : zeros);
    assert.equal(Reflect.apply(f,self,args),self,path);
    state(self,zeros);
    fill++;
    reset=true;
    return self;
  });
  watch(ctx.Uint8Array.prototype,"setFromBase64",(f,self,args)=>{
    const i=calls++;
    assert.ok(i<=stop,path);
    const row=rows[i];
    assert.equal(inside,row.bad,path);
    assert.equal(reset,!row.bad,path);
    reset=false;
    assert.equal(args.length,2,path);
    assert.equal(args[0],row.s,path);
    assert.equal(ctx[row.bad ? "invalid" : "valid"],row.s,path);
    assert.equal(ctx.lastChunkHandling,row.mode,path);
    const opts=args[1];
    assert.equal(Object.getPrototypeOf(opts),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(opts),["lastChunkHandling"],path);
    assert.deepEqual({...opts},{lastChunkHandling:row.mode},path);
    assert.ok(!options.has(opts),path);
    options.add(opts);
    state(self,zeros);
    let out;
    try { out=Reflect.apply(f,self,args); }
    catch (e) {
      assert.ok(row.bad || i===stop,path);
      assert.equal(Object.getPrototypeOf(e),ctx.SyntaxError.prototype,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      state(self,row.bad ? zeros : last.written);
      if (i===stop) raised=e;
      throw e;
    }
    assert.ok(!row.bad && i<stop,path);
    state(self,bytes);
    result(out,ctx);
    assert.ok(!outputs.has(out),path);
    outputs.add(out);
    return previous=out;
  });
  return error=>{
    assert.equal(error,raised,path);
    assert.equal(ctx.result,previous,path);
    assert.deepEqual([calls,throws,fill,checks,options.size,outputs.size,errors.size,inside,reset],
      [stop+1,12,stop-11,(stop-12)*5,stop+1,stop-12,13,false,false],path);
    state(ctx.u8,last.written);
  };
}

export function observeUint8LimitDifference({row,source,profile},harness) {
  validateUint8LimitDifference(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const mode of row.modes) {
    const text=(mode==="strict" ? '"use strict";\n' : "")+source;
    const script=new Script(text,{filename:path});
    const plain=realm(harness);
    const e=original(script,plain);
    const extra=realm(harness);
    assert.notEqual(plain.SyntaxError,extra.SyntaxError,path);
    const finish=trace(extra);
    const second=original(script,extra);
    assert.equal(second.message,e.message,path);
    finish(second);
  }
  return row.modes.length;
}
