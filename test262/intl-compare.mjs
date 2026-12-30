import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/String/prototype/localeCompare/missing-arguments-coerced-to-undefined.js","f8a7d968ca63e887afd743ab03747c5b870e55b83444b33ca8f0940ada9cdbdd"],
  ["test/intl402/String/prototype/localeCompare/that-arg-coerced-to-string.js","659822455bd17a12289c28d90d681b49fcdc2ba84a7bc2c0b456e002cf97a3e5"],
  ["test/intl402/String/prototype/localeCompare/this-value-coerced-to-string.js","fd0593c8f50c51c3c307de2c11cb4db860610fa0b5d16f7572c1ebf7893b1444"]
]);
const missing=path=>path.endsWith("missing-arguments-coerced-to-undefined.js");
const table=["true","5","hello","good bye"];
const samples=["a","t","u","undefined","UNDEFINED","nicht definiert","xyz","未定义"];
const first="String.prototype.localeCompare does not treat missing 'that' argument as undefined.";
const second="String.prototype.localeCompare does not treat undefined 'that' argument as \"undefined\".";
export const intlCompareSite=path=>files.has(path);
export const intlCompareCount=path=>missing(path)?samples.length*4:table.length*table.length;
export function intlCompareMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlCompare",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
function compared(ctx,x,y,path) {
  const n=new ctx.Intl.Collator().compare(x,y);
  assert.equal(typeof n,"number",path);
  assert.ok(!Number.isNaN(n),path);
  return n;
}
export function preflightIntlCompare(ctx,path) {
  assert.ok(files.has(path),path);
  const locale=new ctx.Intl.Collator().resolvedOptions().locale;
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  if(missing(path)) {
    for(const x of samples) {
      // Each pair uses two independently constructed default Collators.
      for(let i=0;i<2;i++) assert.ok(Object.is(compared(ctx,x,"undefined",path),
        compared(ctx,x,"undefined",path)),path);
    }
  } else for(const x of table) for(const y of table) {
    assert.equal(compared(ctx,x,y,path)===0,x===y,path);
  }
  return intlCompareCount(path);
}

function observeMissing(ctx,script,path,hook) {
  let calls=0,checks=0,previous,pending;
  hook(ctx.String.prototype,"localeCompare",{apply(fn,self,args) {
    const turn=calls%4;
    const row=Math.floor(calls/4);
    assert.equal(pending,undefined,path);
    assert.equal(ctx.i,row,path);
    assert.equal(self,ctx.thisValues[row],path);
    assert.equal(self,samples[row],path);
    assert.deepEqual(Array.from(args),turn===0?[]:turn===3?["undefined"]:[undefined],path);
    const cmp=Reflect.apply(fn,self,args);
    assert.ok(typeof cmp==="number"&&!Number.isNaN(cmp),path);
    if(turn%2===0) previous=cmp;
    else {
      assert.ok(Object.is(previous,cmp),path);
      pending=[previous,cmp,turn===1?first:second];
    }
    calls++;
    return cmp;
  }});
  hook(ctx.assert,"sameValue",{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.deepEqual(Array.from(args),pending,path);
    pending=undefined;
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(ctx.i,samples.length,path);
  assert.deepEqual(Array.from(ctx.thisValues),samples,path);
  assert.equal(pending,undefined,path);
  assert.equal(calls,2*checks,path);
  return calls;
}

function observePairs(ctx,script,path,hook) {
  const left=path.endsWith("/that-arg-coerced-to-string.js");
  const trace=[];
  let obj,inside=false,inc=0,pending,calls=0,checks=0;
  function arm() {
    const inputs=left?ctx.thatValues:ctx.thisValues;
    const plain=left?ctx.thisValues:ctx.thatValues;
    assert.deepEqual(Array.from(plain),table,path);
    assert.equal(inputs.length,4,path);
    assert.deepEqual([inputs[0],inputs[1],inputs[2]],[true,5,"hello"],path);
    obj=inputs[3];
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(obj),["toString"],path);
    hook(ctx.Object.prototype,"valueOf",{apply(fn,self,args) {
      if(self!==obj) return Reflect.apply(fn,self,args);
      assert.equal(inside,false,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,obj,path);
      trace.push("fallback");
      return result;
    }});
    hook(obj,"toString",{apply(fn,self,args) {
      assert.equal(self,obj,path);
      assert.equal(args.length,0,path);
      const text=Reflect.apply(fn,self,args);
      assert.equal(text,"good bye",path);
      trace.push(inside?"conversion":"message");
      return text;
    }});
  }
  hook(ctx.String.prototype,"localeCompare",{apply(fn,self,args) {
    if(calls===0) arm();
    assert.equal(pending,undefined,path);
    const [i,j]=[Math.floor(calls/4),calls%4];
    assert.deepEqual([ctx.i,ctx.j],[i,j],path);
    assert.equal(self,ctx.thisValues[i],path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.thatValues[j],path);
    const custom=(left?j:i)===3;
    inc+=Number(custom);
    assert.equal(trace.length,0,path);
    inside=true;
    let cmp;
    try {cmp=Reflect.apply(fn,self,args);}
    finally {inside=false;}
    assert.ok(typeof cmp==="number"&&!Number.isNaN(cmp),path);
    assert.deepEqual(trace,custom?["conversion"]:[],path);
    const msg="localeCompare treats "+table[i]+" and "+table[j]+" as "+
      (cmp===0?"equal":"different")+".";
    pending={custom,expected:[cmp===0,i===j,msg]};
    calls++;
    return cmp;
  }});
  hook(ctx.assert,"sameValue",{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.ok(pending,path);
    assert.deepEqual(Array.from(args),pending.expected,path);
    assert.deepEqual(trace,pending.custom?["conversion","fallback","message"]:[],path);
    trace.length=0;
    pending=undefined;
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual([ctx.i,ctx.j],[4,4],path);
  assert.equal(inc,4,path);
  assert.equal(pending,undefined,path);
  assert.equal(calls,checks,path);
  return calls;
}

export function traceIntlCompare(ctx,script,path) {
  const wanted=preflightIntlCompare(ctx,path);
  const undo=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  try {
    const n=(missing(path)?observeMissing:observePairs)(ctx,script,path,hook);
    assert.equal(n,wanted,path);
    return n;
  } finally {
    for(const restore of undo) restore();
  }
}
