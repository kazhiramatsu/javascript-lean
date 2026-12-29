import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/encodeURI/S15.1.3.3_A2.2_T1.js",{"sha256":"77a8b0cc2c8aa7900c4a5b8ca4a06f0468f83b3736795111723c5cac8aa94fe3","kind":"two","probes":1920,"profile":"uriWrite","first":128,"end":2048,"width":2,"name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A2.3_T1.js",{"sha256":"2cb9d2c31f68904e3e7430180ed73207437e621dcad89e301535b5b19b875e94","kind":"before","probes":53248,"profile":"uriWrite","first":2048,"end":55296,"width":3,"name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A2.4_T1.js",{"sha256":"b8ccf01fa45e2ff2dabaada1d70fa84a17836f90c661fcd53c7c8acc6cda0e4b","kind":"highs","probes":3072,"profile":"uriWrite","first":55296,"end":56320,"width":4,"table":[56320,56831,57343],"name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A2.4_T2.js",{"sha256":"a2592a607aa23c7eff0d38e5534192f9a54ae66be58e65b251dcdcafeffdbb70","kind":"lows","probes":3072,"profile":"uriWrite","first":56320,"end":57344,"width":4,"table":[55296,56319,55807],"name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A2.5_T1.js",{"sha256":"019ff8410cdaa6e14ab0529636ea0701593c3f3cda61d80e5a5e2efe8c95977d","kind":"after","probes":8192,"profile":"uriWrite","first":57344,"end":65536,"width":3,"name":"encodeURI"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.2_T1.js",{"sha256":"d9a9f7c215f60a6679acacb3a8bf8fd9f53e1d7b7ac59df51763883e90087577","kind":"two","probes":1920,"profile":"uriWrite","first":128,"end":2048,"width":2,"name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.3_T1.js",{"sha256":"ef275ea06f7204166291b81f8eb15cf4fdf15f672b974e458c1a61b0210a13b1","kind":"before","probes":53248,"profile":"uriWrite","first":2048,"end":55296,"width":3,"name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.4_T1.js",{"sha256":"7eea322286cce84f52788386f3b38e3879d5291d2ff9001eb12ea58c3cfca99f","kind":"highs","probes":3072,"profile":"uriWrite","first":55296,"end":56320,"width":4,"table":[56320,56831,57343],"name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.4_T2.js",{"sha256":"3746c90ea993073701ab227e5bb7c95a4589e9859690f42809f082a8ea7f915d","kind":"lows","probes":3072,"profile":"uriWrite","first":56320,"end":57344,"width":4,"table":[55296,56319,55807],"name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A2.5_T1.js",{"sha256":"e9544d19fde6611338827c374ecc762c6fc179088703dc5e6ecaab7d107d241e","kind":"after","probes":8192,"profile":"uriWrite","first":57344,"end":65536,"width":3,"name":"encodeURIComponent"}],
]);

const profile = "uriWrite";
const extra = "decimalToHexString.js";
const helpers = new Map([...scripts,[extra,"bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"]]);
const gate = pinned(cases,new Map([[profile,{scriptTimeoutMs:5000,includes:[extra],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;
function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
}


const percent = Array.from({length:256},(_,n)=>"%"+n.toString(16).toUpperCase().padStart(2,"0"));
const apply = Reflect.apply;

function capture(ctx,path,{name,kind,first,end,width,table,probes},instrument) {
  const columns=table?.length ?? 1;
  let stage=0,reads=0,rows=0,helpers=0,encoded=0,restored=false;
  const undo=[];
  const bad=label=>assert.fail(path+" at iteration "+rows+", phase "+stage+": "+label);
  function sample(n) {
    const index=first+Math.floor(n/columns), j=n%columns;
    const units=!table ? [index] : kind==="highs" ? [index,table[j]] : [table[j],index];
    const text=String.fromCharCode(...units), point=text.codePointAt(0);
    const bytes=Buffer.from(text,"utf8");
    assert.equal(bytes.length,width,path);
    const spelling=Array.from(bytes,b=>percent[b]).join("");
    return {index,j,units,text,point,bytes,spelling};
  }
  let active=sample(0);
  function checkState(valueReady) {
    if(rows>=probes || ctx.index!==active.index) bad("outer index");
    if(ctx.count!==active.index-first+(table ? 0 : 1)) bad("outer counter");
    if(table && (ctx.indexC!==active.j || ctx.res!==true)) bad("inner index or status");
    if(table && valueReady && ctx.index1!==active.point) bad("surrogate arithmetic");
  }
  // This accessor is confined to the secondary realm. It captures the
  // array at its initial assignment, before the very first index read.
  function watch() {
    assert.equal(Object.hasOwn(ctx,"chars"),false,path);
    let saved;
    Object.defineProperty(ctx,"chars",{
      configurable:true,enumerable:true,get(){return saved;},
      set(xs) {
        if(saved!==undefined) bad("table overwritten");
        assert.deepEqual([...xs],table,path);
        saved=xs;
        for(let j=0;j<columns;j++) {
          const d=Object.getOwnPropertyDescriptor(xs,j);
          if(!d.writable || !d.configurable || !d.enumerable || d.value!==table[j]) bad("table descriptor");
          Object.defineProperty(xs,j,{enumerable:true,configurable:true,get(){
            if(this!==xs || j!==active.j || (reads===0?stage!==0:reads!==1||stage!==width))
              bad("table read order or receiver");
            checkState(reads===1);
            reads++;
            return d.value;
          }});
          undo.push(()=>Object.defineProperty(xs,j,d));
        }
      }
    });
    undo.push(()=>{
      if(saved===undefined) bad("missing table");
      Object.defineProperty(ctx,"chars",{value:saved,writable:true,configurable:true,enumerable:true});
      restored=true;
    });
  }
  if(instrument) {
    if(table) watch();
    track(ctx,"decimalToHexString",()=>bad("diagnostic reached"));
    track(ctx,"decimalToPercentHexString",(fn,self,args)=>{
      checkState(true);
      if(stage>=width || reads!==(table ? 1 : 0)) bad("helper phase");
      const b=active.bytes[width-1-stage];
      if(args.length!==1 || args[0]!==b) bad("byte argument");
      const out=apply(fn,self,args);
      if(out!==percent[b]) bad("percent spelling");
      helpers++;stage++;
      return out;
    });
    track(ctx.String,"fromCharCode",(fn,self,args)=>{
      checkState(true);
      if(stage!==width || reads!==(table ? 2 : 0)) bad("string phase");
      if(args.length!==active.units.length || args[0]!==active.units[0] ||
          (table && args[1]!==active.units[1])) bad("UTF-16 unit order");
      const out=apply(fn,self,args);
      if(out!==active.text) bad("string construction");
      stage++;
      return out;
    });
    track(ctx,name,(fn,self,args)=>{
      if(stage!==width+1 || args.length!==1 || args[0]!==active.text || ctx.str!==active.text)
        bad("encoder argument or order");
      const value=apply(fn,self,args);
      if(value!==active.spelling) bad("encoded result");
      encoded++;stage++;
      return value;
    });
    track(ctx.String.prototype,"toUpperCase",(fn,self,args)=>{
      if(stage!==width+2 || self!==active.spelling || args.length!==0) bad("uppercase receiver");
      const value=apply(fn,self,args);
      if(value!==active.spelling) bad("uppercase result");
      stage=0;reads=0;rows++;
      if(rows<probes) active=sample(rows);
      return value;
    });
  }
  return result=>{
    for(const restore of undo) restore();
    const last=sample(probes-1);
    assert.equal(result,undefined,path);
    assert.equal(ctx.count,end-first,path);
    assert.equal(ctx.index,end,path);
    assert.equal(ctx.errorCount,0,path);
    assert.equal(ctx.indexO,0,path);
    assert.equal(ctx.indexP,undefined,path);
    assert.equal(ctx.hexP,undefined,path);
    assert.equal(ctx.hexO,undefined,path);
    assert.equal(ctx.str,last.text,path);
    for(let i=1;i<=width;i++) assert.equal(ctx["hex"+i],percent[last.bytes[width-i]],path);
    if(table) {
      if(instrument) assert.equal(restored,true,path);
      assert.deepEqual([...ctx.chars],table,path);
      assert.equal(ctx.indexC,columns,path);
      assert.equal(ctx.index1,last.point,path);
      assert.equal(ctx.res,true,path);
    }
    if(instrument) {
      assert.equal(rows,probes,path);
      assert.equal(helpers,width*probes,path);
      assert.equal(encoded,probes,path);
      assert.equal(stage,0,path);
      assert.equal(reads,0,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const uriWrite = makeObserver(cases,monitor);
