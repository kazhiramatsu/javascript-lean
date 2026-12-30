import assert from "node:assert/strict";
import {Script} from "node:vm";
import {observePredecessors} from "./intl-duration-time.mjs";
import {watchDurationBag} from "./intl-duration-reject.mjs";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
    ["test/intl402/DurationFormat/prototype/format/duration-out-of-range-3.js","f7118abbb3a8718adbf473ef2ce373d04da10542dabdb81668e70e2663657656"]
]);
export const intlDurationSplitSite=path=>files.has(path);
export function intlDurationSplitMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationSplit",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}


const names=["days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const readOrder=["days","hours","microseconds","milliseconds","minutes","nanoseconds","seconds"];
const scales=[86400000000000n,3600000000000n,60000000000n,1000000000n,1000000n,1000n,1n];
const limit=(1n<<53n)*1000000000n;
const message="Invalid object : #<Object>";

// The expected prefix is derived with integer arithmetic. The first 18
// trials use an exact leading component. The first inexact quotient is
// adjusted down by 1024 milliseconds via aliased Float64 and BigUint64.
function plan() {
  const events=[{op:"BigInt",args:[Number.MAX_SAFE_INTEGER],out:9007199254740991n}];
  const coercion=(op,x,out)=>events.push({op,args:[x],out});
  const next=[];
  for(let i=0;i<6;i++) for(let j=i+1;j<7;j++) {
    const components=names.map(()=>0n);
    const n=(limit-1n)/scales[i];
    const x=Number(n), adjusted=BigInt(x);
    coercion("Number",n,x);
    coercion("BigInt",x,adjusted);
    if(adjusted>n) {
      assert.equal(i,4);
      assert.equal(j,5);
      components[i]=limit/scales[i]-1024n;
      coercion("Number",n,x);
      coercion("isFinite",x,true);
      next.push([x,Number(components[i])]);
      coercion("BigInt",Number(components[i]),components[i]);
    } else components[i]=adjusted;
    coercion("Number",components[i],Number(components[i]));
    let left=limit-1n-components[i]*scales[i];
    for(let k=j;k<names.length;k++) {
      components[k]=left/scales[k];
      left%=scales[k];
      coercion("Number",components[k],Number(components[k]));
    }
    assert.equal(left,0n);
    events.push({op:"sameValue",args:[0n,0n,"zero remaining nanoseconds"]});
    for(const bump of [false,true]) for(const sign of [1n,-1n]) {
      const fields={};
      let total=0n;
      for(const [k,c] of components.entries()) {
        const v=sign*(c+BigInt(bump&&k===6));
        const value=Number(v);
        assert.equal(BigInt(value),v);
        total+=v*scales[k];
        fields[names[k]]=value;
      }
      assert.equal(total,sign*(limit-1n+BigInt(bump)));
      const detail='Duration "' + JSON.stringify(fields) + '" ' + (bump?"throws":"doesn\'t throw");
      if(sign<0n) events.push({op:"keys",fields});
      if(!bump) {
        const fail=i===4&&j===5;
        events.push({op:"format",fields,fail,abrupt:fail});
        if(fail) return {events,next};
        events.push({op:"stringify",fields},{op:"sameValue",args:["string","string",detail]});
      } else {
        events.push({op:"stringify",fields},{op:"throws",detail},{op:"format",fields,abrupt:true});
      }
    }
  }
  assert.fail("missing first split-duration divergence");
}

function state(ctx,path,expected) {
  const [df,units,zero,maximum]=new Script("[df,units,zeroDuration,maxTimeDuration]")
    .runInContext(ctx,{timeout:1000});
  if(expected) assert.equal(df,expected,path);
  assert.equal(Object.getPrototypeOf(df),ctx.Intl.DurationFormat.prototype,path);
  assert.deepEqual(Array.from(units),names,path);
  watchDurationBag(ctx,path,zero,Object.fromEntries(names.map(x=>[x,0])));
  assert.equal(maximum,limit-1n,path);
}

function range(e,ctx,path) {
  assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
  assert.equal(e.message,message,path);
  return true;
}

// Keep the real target and receiver on throws. An outer Proxy can change
// a V8 error description. Only existing enumerable data fields are watched
// on those calls. Observe all ten Gets, including absence, on successes.
function invoke(fn,self,bag,ctx,path,step) {
  const observed=watchDurationBag(ctx,path,bag,step.fields);
  if(!step.abrupt) {
    const text=Reflect.apply(fn,self,[observed.proxy]);
    observed.readThrough();
    assert.equal(typeof text,"string",path);
    return text;
  }
  const saved=Object.getOwnPropertyDescriptors(bag);
  const reads=[];
  try {
    for(const k of names) Object.defineProperty(bag,k,{
      enumerable:true,configurable:true,get(){reads.push(k);return saved[k].value;}
    });
    Reflect.apply(fn,self,[bag]);
  } catch(e) {
    range(e,ctx,path);
    assert.deepEqual(reads,readOrder,path);
    throw e;
  } finally {
    Object.defineProperties(bag,saved);
  }
  assert.fail("expected a split-duration RangeError");
}

export function observeIntlDurationSplit(script,path,fresh) {
  assert.ok(files.has(path),path);
  const ordinary=fresh();
  assert.throws(()=>script.runInContext(ordinary,{timeout:5000}),e=>{
    range(e,ordinary,path);
    // The pinned text calls format(maxDuration) at line 157. The injected
    // use-strict directive adds exactly one line.
    assert.ok([157,158].some(line=>e.stack.includes(path+":"+line+":")),e.stack);
    return true;
  },path);
  state(ordinary,path);
  const ctx=fresh(), undo=[], seen=new Set(), thrown=new Set();
  const {events,next}=plan();
  let at=0, instance, failure, pending, current, sameValue=0, throws=0, calls=0;
  const step=op=>{
    assert.equal(events[at]?.op,op,path+" operation "+at);
    return events[at++];
  };
  const finishViews=observePredecessors(undo,ctx,path,next);
  hookNumberUnit(undo,ctx.Intl,"DurationFormat",{
    construct(fn,args,target) {
      assert.equal(instance,undefined,path);
      assert.equal(at,0,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.DurationFormat,path);
      instance=Reflect.construct(fn,args,target);
      return instance;
    }
  },path);
  function scalar(obj,key) {
    hookNumberUnit(undo,obj,key,{
      apply(fn,self,args) {
        assert.ok(instance,path);
        const e=step(key);
        assert.deepEqual(Array.from(args),e.args,path);
        const x=Reflect.apply(fn,self,args);
        assert.equal(x,e.out,path);
        if(key==="sameValue")sameValue++;
        return x;
      }
    },path);
  }
  scalar(ctx.Number,"isFinite");
  scalar(ctx,"Number");
  scalar(ctx,"BigInt");
  scalar(ctx.assert,"sameValue");
  hookNumberUnit(undo,ctx.Object,"keys",{
    apply(fn,self,args) {
      const e=step("keys");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.ok(!seen.has(args[0]),path);
      const plain=Object.fromEntries(names.map(k=>[k,Math.abs(e.fields[k])]));
      watchDurationBag(ctx,path,args[0],plain);
      pending=args[0];
      const out=Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(out),names,path);
      return out;
    }
  },path);
  hookNumberUnit(undo,ctx.JSON,"stringify",{
    apply(fn,self,args) {
      const e=step("stringify");
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      if(pending) assert.equal(args[0],pending,path);
      if(current) assert.equal(args[0],current,path);
      else pending=args[0];
      current=undefined;
      watchDurationBag(ctx,path,args[0],e.fields);
      const reads=[];
      const proxy=new Proxy(args[0],{get(o,k,r){reads.push(k);return Reflect.get(o,k,r);}});
      const text=Reflect.apply(fn,self,[proxy]);
      assert.deepEqual(reads,["toJSON",...names],path);
      assert.equal(text,JSON.stringify(e.fields),path);
      return text;
    }
  },path);
  hookNumberUnit(undo,ctx.assert,"throws",{
    apply(fn,self,args) {
      const e=step("throws");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(args[1].length,0,path);
      assert.equal(args[2],e.detail,path);
      const before=thrown.size;
      const out=Reflect.apply(fn,self,args);
      assert.equal(thrown.size,before+1,path);
      throws++;
      return out;
    }
  },path);
  hookNumberUnit(undo,ctx.Intl.DurationFormat.prototype,"format",{
    apply(fn,self,args) {
      const e=step("format");
      assert.equal(self,instance,path);
      assert.equal(args.length,1,path);
      assert.ok(!seen.has(args[0]),path);
      if(pending) assert.equal(args[0],pending,path);
      pending=undefined;
      seen.add(args[0]);
      calls++;
      if(!e.abrupt) current=args[0];
      try { return invoke(fn,self,args[0],ctx,path,e); }
      catch(reason) {
        assert.ok(e.abrupt,path);
        range(reason,ctx,path);
        assert.ok(!thrown.has(reason),path);
        thrown.add(reason);
        if(e.fail) failure=reason;
        throw reason;
      }
    }
  },path);
  try {
    assert.throws(()=>script.runInContext(ctx,{timeout:5000}),e=>e===failure&&range(e,ctx,path),path);
    assert.ok(failure,path);
    assert.equal(at,events.length,path);
    assert.equal(sameValue,55,path);
    assert.equal(throws,36,path);
    assert.equal(calls,73,path);
    assert.equal(thrown.size,37,path);
    assert.equal(current,undefined,path);
    assert.equal(pending,undefined,path);
    assert.equal(finishViews(),1,path);
    state(ctx,path,instance);
    return sameValue+throws;
  } finally {
    for(const restore of undo) restore();
  }
}
