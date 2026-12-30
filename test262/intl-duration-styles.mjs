import assert from "node:assert/strict";
import {Script} from "node:vm";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/constructor-options-fractionalDigits-valid.js","abcc1735f95786bd4a5ea3898e574f10c0a4168b9b192e0dd898a8474d868d22"],
  ["test/intl402/DurationFormat/constructor-options-style-conflict.js","cc705f1d1d27ff6ef68991ca0280d269819b5219a466528915181f1cb41b28f5"],
  ["test/intl402/DurationFormat/constructor-unit-style-defaults.js","67eacac1a44eae076f4630b9947df3b3e09590ab85a3e1e13d3420a545ea7499"],
  ["test/intl402/DurationFormat/prototype/resolvedOptions/return-keys-order-default.js","3119b60a5433c5f0a5b2554c79691b038deda8c781d6986f51fcbc432e6cec95"]
]);
export const intlDurationStylesSite=path=>files.has(path);
const keysCase=path=>path.endsWith("/return-keys-order-default.js");
export function intlDurationStylesMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  const includes=keysCase(path)?["compareArray.js"]:[];
  assert.equal(profile,keysCase(path)?"intlDurationStylesKeys":"intlDurationStyles",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],includes,["assert.js","sta.js",...includes],
      ["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const fields=units.flatMap(k=>[k,k+"Display"]);
const full=["localeMatcher","numberingSystem","style",...fields,"fractionalDigits"];
const keys=["locale","numberingSystem","style",...fields];
const clock=units.slice(4);
const trail=clock.slice(1);
const data=value=>({value,writable:true,enumerable:true,configurable:true});
function checkObject(ctx,bag,record,path) {
  assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(bag),Object.keys(record),path);
  for(const [k,v] of Object.entries(record))
    assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),data(v),path);
}
function conflicts() {
  const bag={}, attempts=[];
  for(const base of ["numeric","2-digit"]) {
    const n=base==="numeric"?6:3;
    for(const k of clock.slice(0,n)) bag[k]=base;
    for(const k of trail.slice(0,n)) {
      for(const v of ["long","short","narrow"]) {
        bag[k]=v;
        attempts.push({bag:{...bag},reads:full.slice(0,full.indexOf(k+"Display")+1),
          message:v+' is an invalid style option value when following a unit with "'+base+'" style'});
      }
      bag[k]=base;
    }
  }
  return {bag,attempts};
}
function successful(path) {
  if(keysCase(path)) return [{compare:true}];
  if(path.endsWith("/constructor-unit-style-defaults.js"))
    return ["numeric","2-digit"].map(hours=>({
      bag:{hours}, checks:trail.map(k=>{
        const expected=clock.indexOf(k)<3?"2-digit":"numeric";
        return [k,expected,k+" default value should be '"+expected+"' when following any "+hours+"-styled unit"];
      })
    }));
  return [0,1,5,9,undefined].map(fractionalDigits=>({
    en:true,bag:{fractionalDigits},
    checks:[["fractionalDigits",fractionalDigits,String(fractionalDigits)+" is supported by DurationFormat"]]
  }));
}

// The untouched source runs separately. In this realm, retain the same bag
// for both conflict phases and record every data read through its display.
export function traceIntlDurationStyles(ctx,script,path) {
  assert.ok(files.has(path),path);
  const reject=path.endsWith("/constructor-options-style-conflict.js");
  const planned=conflicts();
  const attempts=reject?planned.attempts:successful(path);
  const C=ctx.Intl.DurationFormat, undo=[], seen=new Set();
  let step=reject?"throws":"new", row=0, column=0, count=0;
  let shared, instance, result, actualKeys;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function fresh(obj) {
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  try {
    if(reject) hook(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(step,"throws",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[2],attempts[row].message,path);
        step="new";
        const value=Reflect.apply(fn,self,args);
        assert.equal(step,"caught",path);
        step="throws"; row++; count++;
        return value;
      }
    });
    hook(ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        assert.equal(step,"new",path);
        assert.equal(target,ctx.Intl.DurationFormat,path);
        const a=attempts[row];
        assert.ok(a,path);
        assert.equal(args.length,a.compare?0:2,path);
        const log=[];
        if(!a.compare) {
          if(a.en) assert.equal(args[0],"en",path);
          else {
            assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
            assert.deepEqual(Array.from(args[0]),[],path);
            fresh(args[0]);
          }
          const bag=args[1];
          if(reject) {
            shared??=bag;
            assert.equal(bag,shared,path);
          } else fresh(bag);
          checkObject(ctx,bag,a.bag,path);
          args=[args[0],new Proxy(bag,{get(o,k,r) {
            const v=Reflect.get(o,k,r);
            log.push([k,v]);
            return v;
          }})];
        }
        try {
          instance=Reflect.construct(fn,args,target);
        } catch(error) {
          assert.ok(reject,path);
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.equal(error.constructor,ctx.RangeError,path);
          assert.deepEqual(log,a.reads.map(k=>[k,a.bag[k]]),path);
          fresh(error);
          step="caught";
          throw error;
        }
        assert.equal(reject,false,path);
        if(!a.compare) assert.deepEqual(log,full.map(k=>[k,a.bag[k]]),path);
        assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
        fresh(instance);
        step="resolve";
        return instance;
      }
    });
    hook(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(step,"resolve",path);
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        result=Reflect.apply(fn,self,args);
        fresh(result);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        step=attempts[row].compare?"keys":"same";
        return result;
      }
    });
    if(keysCase(path)) {
      hook(ctx.Object,"keys",{
        apply(fn,self,args) {
          assert.equal(step,"keys",path);
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],result,path);
          actualKeys=Reflect.apply(fn,self,args);
          assert.equal(Object.getPrototypeOf(actualKeys),ctx.Array.prototype,path);
          assert.deepEqual(Array.from(actualKeys),keys,path);
          step="compare";
          return actualKeys;
        }
      });
      hook(ctx.assert,"compareArray",{
        apply(fn,self,args) {
          assert.equal(step,"compare",path);
          assert.equal(self,ctx.assert,path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],actualKeys,path);
          assert.notEqual(args[0],args[1],path);
          assert.deepEqual(Array.from(args[1]),keys,path);
          const value=Reflect.apply(fn,self,args);
          step="new"; row++; count++;
          return value;
        }
      });
    } else if(!reject) hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(step,"same",path);
        assert.equal(self,ctx.assert,path);
        const [k,v,msg]=attempts[row].checks[column];
        assert.deepEqual(Array.from(args),[v,v,msg],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,k),v===undefined?undefined:data(v),path);
        if(v===undefined) assert.ok(!(k in result),path);
        const value=Reflect.apply(fn,self,args);
        count++;
        if(++column===attempts[row].checks.length) { column=0; step="new"; row++; }
        return value;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2400}),reject?"2-digit":undefined,path);
    assert.equal(step,reject?"throws":"new",path);
    assert.equal(row,attempts.length,path);
    if(reject) {
      assert.equal(new Script("invalidOptions").runInContext(ctx,{timeout:500}),shared,path);
      checkObject(ctx,shared,planned.bag,path);
    }
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
