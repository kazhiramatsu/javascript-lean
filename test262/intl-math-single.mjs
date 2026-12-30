import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/NumberFormat/prototype/format/default-value.js","940abef11d8dd80fc8b125642efa4ed0b0fa224afd35b1603a4f6293de929c08"],
  ["test/intl402/NumberFormat/prototype/format/value-tonumber.js","ecf84de483d81e5ccef5145c4065ceb2d183fc72d54d1781910c52de5b86c78f"],
  ["test/intl402/NumberFormat/prototype/formatToParts/default-parameter.js","ce652d6c917ecf7d100075fc61ec3d4ab52a8cf2dc50da008f5e1b1d6d3ae7b5"],
  ["test/intl402/NumberFormat/prototype/formatToParts/value-tonumber.js","ec2d2f5eb7d46b32eeb69ce2ea8eaf22a6e71545bd80b33dbd8fff6af8b428fe"]
]);

const parts=path=>path.includes("/formatToParts/");
const table=path=>path.endsWith("/value-tonumber.js");
const single=path=>parts(path)&&!table(path);
const values=[[undefined,NaN],[null,0],[true,1],[false,0],["42",42],["foo",NaN],
  ["Infinity",Infinity],["-Infinity",-Infinity]];
const input=path=>values.slice(0,parts(path)?6:8);
const message="ToNumber(arg) throws a TypeError when arg is of type 'Symbol'";
export const intlMathSingleSite=path=>files.has(path);
export const intlMathSingleProfile=path=>files.has(path)?
  (single(path)?"intlMathSingleNaN":"intlMathSingle"):undefined;
export const intlMathSingleCount=path=>table(path)?2*input(path).length+3:3;
export function intlMathSingleMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,intlMathSingleProfile(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],table(path)?["Symbol"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlMathSingle(ctx,path) {
  assert.ok(files.has(path),path);
  const nf=new ctx.Intl.NumberFormat();
  const locale=nf.resolvedOptions().locale;
  assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  if(single(path)) {
    const ps=nf.formatToParts(NaN);
    assert.equal(ps.length,1,path);
    assert.equal(ps[0].type,"nan",path);
    assert.equal(typeof ps[0].value,"string",path);
    assert.equal(ps[0].value,nf.format(NaN),path);
  }
  return intlMathSingleCount(path);
}

// The script's Array and iterator intrinsics remain untouched. All formatter
// results are returned to the script unmodified. Only the dummy's own hook
// is temporarily interposed, with a direct call to the original closure.
export function traceIntlMathSingle(ctx,script,path) {
  const total=preflightIntlMathSingle(ctx,path);
  const entries=table(path)?input(path).flat():[],Service=ctx.Intl.NumberFormat;
  const proto=Service.prototype,desc=Object.getOwnPropertyDescriptor(proto,"format");
  const undo=[],objects=new Set(),results=[],expected=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const count=table(path)?entries.length:0,isParts=parts(path),isTable=table(path);
  let nf,original,wrapped,checks=0,reads=0,calls=0,hints=0,caught=0,throwing=false;
  function fresh(x,p) {
    assert.equal(Object.getPrototypeOf(x),p,path);
    assert.ok(!objects.has(x),path);
    objects.add(x);
  }
  function observe(fn,self,args,asParts) {
    const k=calls++;
    assert.ok(nf&&k<total,path);
    assert.equal(self,nf,path);
    assert.equal(expected.length,0,path);
    assert.equal(asParts,isParts&&(isTable||k<2),path);
    if(!isTable) {
      const schedule=isParts?[[],[undefined],[NaN]]:[[NaN],[],[undefined]];
      assert.deepEqual(Array.from(args),schedule[k],path);
    } else {
      assert.equal(args.length,1,path);
      if(k<count) assert.ok(Object.is(args[0],entries[k]),path+" input "+k);
      if(k===count+1) assert.equal(args[0],1,path);
    }
    let restore;
    if(isTable&&k===count) {
      const dummy=args[0],key=ctx.Symbol.toPrimitive;
      fresh(dummy,ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(dummy),[key],path);
      const d=Object.getOwnPropertyDescriptor(dummy,key);
      assert.ok(d.writable&&d.configurable&&d.enumerable&&typeof d.value==="function",path);
      Object.defineProperty(dummy,key,{...d,value:new Proxy(d.value,{apply(orig,recv,xs){
        assert.equal(recv,dummy,path);
        assert.deepEqual(Array.from(xs),["number"],path);
        assert.equal(++hints,1,path);
        const out=Reflect.apply(orig,recv,xs);
        assert.equal(out,1,path);
        return out;
      }})});
      restore=()=>Object.defineProperty(dummy,key,d);
    }
    if(isTable&&k===count+2) {
      assert.ok(throwing,path);
      assert.equal(typeof args[0],"symbol",path);
      assert.equal(ctx.Symbol.keyFor(args[0]),undefined,path);
      assert.equal(args[0].description,undefined,path);
      try { Reflect.apply(fn,self,args); }
      catch(error) {
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        caught++;
        throw error;
      }
      assert.fail("Symbol did not throw: "+path);
    }
    let result;
    try { result=Reflect.apply(fn,self,args); }
    finally { restore?.(); }
    if(asParts) {
      assert.ok(Array.isArray(result)&&result.length>0,path);
      fresh(result,ctx.Array.prototype);
      for(let j=0;j<result.length;j++) {
        const part=result[j];
        fresh(part,ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(part),["type","value"],path);
        for(const key of ["type","value"]) {
          const d=Object.getOwnPropertyDescriptor(part,key);
          assert.ok(d.writable&&d.enumerable&&d.configurable,path);
          assert.equal(typeof d.value,"string",path);
        }
      }
    } else assert.equal(typeof result,"string",path);
    results.push(result);
    if(isTable&&k%2===1) {
      const actual=results[k-1];
      if(asParts) {
        expected.push([actual.length,result.length]);
        assert.equal(actual.length,result.length,path);
        for(let i=0;i<result.length;i++) for(const key of ["type","value"])
          expected.push([actual[i][key],result[i][key]]);
      } else expected.push([actual,result]);
      if(k===count+1) expected.push([1,1]);
    } else if(!isTable&&!isParts&&k>0) expected.push([result,results[0]]);
    else if(!isTable&&isParts&&k===2) {
      for(let j=0;j<2;j++) {
        assert.equal(results[j].length,1,path);
        assert.equal(results[j][0].type,"nan",path);
        assert.equal(results[j][0].value,result,path);
      }
      expected.push([true,"formatToParts() should be equivalent to formatToParts(undefined)"],
        [true,"Both implicit and explicit calls should have the correct result"]);
    }
    return result;
  }
  try {
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      assert.equal(nf,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.NumberFormat,path);
      nf=Reflect.construct(fn,args,target);
      fresh(nf,proto);
      return nf;
    }});
    Object.defineProperty(proto,"format",{...desc,get:new Proxy(desc.get,{apply(fn,self,args) {
      assert.equal(self,nf,path);
      assert.equal(args.length,0,path);
      const format=Reflect.apply(fn,self,args);
      reads++;
      if(!original) {
        original=format;
        wrapped=new Proxy(format,{apply(f,t,xs) {return observe(f,t,xs,false);}});
      }
      assert.equal(original,format,path);
      return wrapped;
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",desc));
    if(isParts) hook(proto,"formatToParts",{apply(f,self,args) {return observe(f,self,args,true);}});
    const test={apply(fn,self,args) {
      assert.ok(expected.length>0,path);
      assert.deepEqual(Array.from(args),expected.shift(),path);
      checks++;
      return Reflect.apply(fn,self,args);
    }};
    if(single(path)) hook(ctx,"assert",test);
    else hook(ctx.assert,"sameValue",test);
    if(isTable) hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],message,path);
      assert.equal(calls,total-1,path);
      assert.equal(expected.length,0,path);
      throwing=true;
      try {return Reflect.apply(fn,self,args);}
      finally {throwing=false;}
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(calls,total,path);
    assert.equal(reads,isParts?(isTable?0:1):total,path);
    assert.equal(hints,isTable?1:0,path);
    assert.equal(caught,isTable?1:0,path);
    assert.equal(expected.length,0,path);
    assert.ok(isTable?checks>input(path).length:checks===2,path);
    return calls;
  } finally {
    for(const restore of undo) restore();
  }
}
