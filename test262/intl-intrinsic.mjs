import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/BigInt/prototype/toLocaleString/taint-Intl-NumberFormat.js","54022ab64dd9436b7df4f567426a8fe01a97e093dc3bf86dfec92c4bc8dc4080"],
  ["test/intl402/Date/prototype/taint-Intl-DateTimeFormat.js","91ada592f07cfb272813f6d45378809ca9284cfdc52006ea5b9ca1b057d86e16"],
  ["test/intl402/Number/prototype/toLocaleString/taint-Intl-NumberFormat.js","6704b5ffba1a066ba1401d4faddac5c75f651d43cf0f752b4985830a49a4d673"],
  ["test/intl402/String/prototype/localeCompare/taint-Intl-Collator.js","80f090e53bb05d0567bf3321eebbde7cd7a44d139d1b86533b173922407647dd"],
  ["test/intl402/BigInt/prototype/toLocaleString/default-options-object-prototype.js","5477d7012ca00d39b55468a29649e307279f3f34b1d6386903f51c54f94a2771"],
  ["test/intl402/Date/prototype/toLocaleString/default-options-object-prototype.js","437acbe8804c485a77927fc89b23c62874d443e61ab9bb86c199a103fe073cea"],
  ["test/intl402/Number/prototype/toLocaleString/default-options-object-prototype.js","a8c6f49b38d39b550ee0f01ce856f46d730a4751b3c49bd876663a8a5bf9bf2f"],
  ["test/intl402/String/prototype/localeCompare/default-options-object-prototype.js","97989bf5602fdddfe7d59e20db0751c220d96b46ce4546f979236861040edcfa"]
]);
const option=path=>path.endsWith("default-options-object-prototype.js");
const route=path=>path.split("/")[2];
const intl={String:"Collator",BigInt:"NumberFormat",Number:"NumberFormat",Date:"DateTimeFormat"};
const property={String:"sensitivity",BigInt:"useGrouping",Number:"maximumFractionDigits",Date:"year"};
const write={String:"base",BigInt:false,Number:1,Date:"2-digit"};
const clockFields=["year","month","day","hour","minute","second"];

export const intlIntrinsicSite=path=>files.has(path);
export const intlIntrinsicProfile=path=>files.has(path)?
  (option(path)?"intlIntrinsicPrototype":"intlIntrinsic"):undefined;
export const intlIntrinsicCount=path=>!option(path)&&route(path)==="Date"?3:1;

export function intlIntrinsicMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,intlIntrinsicProfile(path),path);
  assert.equal(row.sha256,files.get(path),path);
  const includes=option(path)?[]:["testIntl.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],route(path)==="BigInt"?["BigInt"]:[],includes,
      ["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

function verifyClock(ctx,path,value,time,f) {
  assert.equal(typeof value,"string",path);
  assert.ok(ctx.Number.isFinite(time),path);
  assert.equal(f.format(time),value,path);
  const parts=f.formatToParts(time);
  assert.ok(parts.filter(p=>p.value.length>0).length>=3,path);
  // Some runtimes replace a non-breaking separator with ASCII space
  // only in the final string. Numeric fields and dayPeriod stay exact.
  let pos=0;
  for(const p of parts) {
    const piece=value.slice(pos,pos+p.value.length);
    if(piece!==p.value) {
      assert.equal(p.type,"literal",path);
      assert.equal(piece,p.value.replace(/[\u00a0\u202f]/g," "),path);
    }
    pos+=piece.length;
  }
  assert.equal(pos,value.length,path);
}

function data(ctx,path) {
  assert.ok(files.has(path),path);
  const kind=route(path),name=intl[kind],poison=option(path),ctor=ctx.Intl[name];
  assert.equal(typeof ctor,"function",path);
  const resolved=new ctor().resolvedOptions();
  assert.match(resolved.locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  const key=property[kind],dirty=write[kind];
  assert.equal(Object.hasOwn(ctx.Object.prototype,key),false,path);
  const result={name,kind,poison,key,dirty,ctor};
  if(!poison) {
    assert.equal(typeof ctx.taintDataProperty,"function",path);
    return result;
  }
  const locale=kind==="BigInt"?"en-US":"en";
  const declared=new ctor(locale);
  const opts=declared.resolvedOptions();
  assert.equal(opts.locale,locale,path);
  if(kind==="String") {
    // The guard uses "en" but the actual localeCompare has no locale argument.
    const d=new ctor();
    assert.equal(d.resolvedOptions().sensitivity,"variant",path);
    assert.equal(d.compare("a","A"),-1,path);
    assert.equal(d.compare("A","a"),1,path);
  } else if(kind==="Date") {
    const fields=Object.create(null);
    for(const k of clockFields) fields[k]="numeric";
    result.reference=new ctor(locale,fields);
    const t=ctx.Date.now();
    verifyClock(ctx,path,result.reference.format(t),t,result.reference);
  } else {
    assert.equal(opts.numberingSystem,"latn",path);
    assert.equal(opts.minimumFractionDigits,0,path);
    assert.equal(opts.maximumFractionDigits,3,path);
    assert.equal(opts.useGrouping,"auto",path);
    const big=kind==="BigInt";
    const digits=Array.from(declared.formatToParts(big?12345n:1.23),p=>[p.type,p.value]);
    assert.deepEqual(digits,big?[["integer","12"],["group",","],["integer","345"]]:
      [["integer","1"],["decimal","."],["fraction","23"]],path);
  }
  return result;
}

export function preflightIntlIntrinsic(ctx,path) {
  data(ctx,path);
  return intlIntrinsicCount(path);
}

// Run this on the result of the first uninstrumented Script as well.
export function checkIntlIntrinsicCompletion(path,result) {
  if(option(path)) assert.equal(result,undefined,path);
  else if(route(path)==="String") assert.ok(typeof result==="number"&&!Number.isNaN(result),path);
  else assert.equal(typeof result,"string",path);
}

export function traceIntlIntrinsic(ctx,script,path) {
  const {name,kind,poison,key,dirty,ctor,reference}=data(ctx,path);
  const home=ctx.Object.prototype,visible=Object.getOwnPropertyDescriptor(ctx.Intl,name);
  const methods=kind==="String"?["localeCompare"]:
    kind==="Date"&&!poison?["toLocaleString","toLocaleDateString","toLocaleTimeString"]:["toLocaleString"];
  const Native=ctx[kind],undo=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const guarded=poison&&kind!=="BigInt";
  const original=Object.getOwnPropertyDescriptor(ctor.prototype,"resolvedOptions").value;
  let setter,guardedInstance,visits=0,checks=0,entered=0,result,clock;
  const consumed=new Set();
  function phase() {
    if(poison) {
      assert.equal(entered,guarded?1:0,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(home,key),
        {value:dirty,writable:true,enumerable:true,configurable:true},path);
    } else {
      const d=Object.getOwnPropertyDescriptor(ctx.Intl,name);
      assert.equal(typeof setter,"function",path);
      assert.deepEqual(d,{set:setter,get:undefined,enumerable:false,configurable:true},path);
      assert.equal(ctx.Intl[name],undefined,path);
    }
  }
  try {
    if(!poison) {
      hook(ctx,"taintDataProperty",{apply(fn,self,args){
        assert.equal(setter,undefined,path);
        assert.equal(visits,0,path);
        assert.deepEqual(Array.from(args),[ctx.Intl,name],path);
        assert.equal(ctx.Intl[name],ctor,path);
        const answer=Reflect.apply(fn,self,args);
        setter=Object.getOwnPropertyDescriptor(ctx.Intl,name).set;
        phase();
        return answer;
      }});
    } else {
      hook(ctx.Intl,name,{construct(fn,args,target) {
        assert.ok(guarded&&!guardedInstance&&!visits,path);
        assert.equal(target,ctx.Intl[name],path);
        assert.deepEqual(Array.from(args),["en"],path);
        assert.equal(Object.hasOwn(home,key),false,path);
        guardedInstance=Reflect.construct(fn,args,target);
        return guardedInstance;
      }});
      hook(ctor.prototype,"resolvedOptions",{apply(fn,self,args) {
        assert.ok(guarded&&guardedInstance&&entered===0,path);
        assert.equal(self,guardedInstance,path);
        assert.equal(fn,original,path);
        assert.equal(args.length,0,path);
        assert.equal(Object.hasOwn(home,key),false,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out.locale,"en",path);
        entered++;
        return out;
      }});
      hook(ctx.assert,kind==="Date"?"notSameValue":"sameValue",{apply(fn,self,args) {
        phase();
        assert.equal(visits,1,path);
        assert.equal(self,ctx.assert,path);
        assert.equal(++checks,1,path);
        assert.equal(args.length,2,path);
        if(kind==="Date") {
          assert.equal(args[0],result.length,path);
          assert.equal(args[1],2,path);
          assert.ok(result.length>=3,path);
        } else {
          assert.equal(args[0],result,path);
          assert.equal(args[1],kind==="String"?-1:kind==="Number"?"1.23":"12,345",path);
        }
        return Reflect.apply(fn,self,args);
      }});
    }
    if(kind==="Date") hook(ctx,"Date",{construct(fn,args,target) {
      phase();
      assert.equal(clock,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Date,path);
      clock=Reflect.construct(fn,args,target);
      assert.ok(!consumed.has(clock),path);
      consumed.add(clock);
      return clock;
    }});
    for(const method of methods) hook(Native.prototype,method,{apply(fn,self,args){
      phase();
      assert.equal(methods[visits++],method,path);
      if(kind==="String") {
        assert.equal(self,"a",path);
        assert.deepEqual(Array.from(args),[poison?"A":"b"],path);
      } else {
        assert.deepEqual(Array.from(args),poison?[kind==="BigInt"?"en-US":"en"]:[],path);
        if(kind==="Date") {
          assert.ok(clock&&self===clock,path);
          assert.equal(Object.getPrototypeOf(self),Native.prototype,path);
        } else if(kind==="BigInt") assert.equal(self,poison?12345n:0n,path);
        else assert.ok(Object.is(self,poison?1.23:0),path);
      }
      result=Reflect.apply(fn,self,args);
      if(kind==="Date") {
        const t=Reflect.apply(Native.prototype.getTime,self,[]);
        assert.ok(Number.isFinite(t),path);
        if(poison) verifyClock(ctx,path,result,t,reference);
        clock=undefined;
      }
      assert.equal(typeof result,kind==="String"?"number":"string",path);
      phase();
      return result;
    }});
    const final=script.runInContext(ctx,{timeout:2500});
    checkIntlIntrinsicCompletion(path,final);
    if(!poison) assert.equal(final,result,path);
    phase();
    assert.equal(clock,undefined,path);
    assert.equal(visits,intlIntrinsicCount(path),path);
    assert.equal(checks,poison?1:0,path);
    return visits;
  } finally {
    for(const restore of undo) restore();
    if(poison) Reflect.deleteProperty(home,key);
    else Object.defineProperty(ctx.Intl,name,visible);
  }
}
