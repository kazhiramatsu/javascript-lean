import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/BigInt/prototype/toLocaleString/throws-same-exceptions-as-NumberFormat.js","0d44bec4cb874877b630784143d6228d89ba05c74cc7e3e182ab7f4e04ccea45"],
  ["test/intl402/Number/prototype/toLocaleString/throws-same-exceptions-as-NumberFormat.js","5fb0a2aaeb84e9af3439b9a52b14466e4cdf97884dba055306ea7ec4376cfcf2"],
  ["test/intl402/String/prototype/localeCompare/throws-same-exceptions-as-Collator.js","aa587e63151aaabcf0935c2e3a09f70059ca8eb2ae23bea694dd1b8ff9b5e46d"]
]);
export const intlNumericAbruptSite=path=>files.has(path);
export function intlNumericAbruptMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlNumericAbrupt",path);
  const features=path.includes("/BigInt/")?["BigInt"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const numeric=["localeMatcher","numberingSystem","style","currency","currencyDisplay",
  "currencySign","unit","unitDisplay","notation","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","roundingIncrement",
  "roundingMode","roundingPriority","trailingZeroDisplay"];
const compare=["usage","localeMatcher","collation","numeric","caseFirst","sensitivity"];

function optionRows(string) {
  return string?[
    [{localeMatcher:null},2],[{usage:"invalid"},1],[{sensitivity:"invalid"},6]
  ]:[
    [{localeMatcher:null},1],[{style:"invalid"},3],[{style:"currency"},4,true],
    [{style:"currency",currency:"ßP"},4],[{maximumSignificantDigits:-Infinity},18]
  ];
}

export function abruptRows(ctx,options,keys) {
  const locales=[null,[NaN],["i"],["de_DE"]].map((value,i)=>({
    value,i,ctor:i<2?ctx.TypeError:ctx.RangeError,kind:"locales",
    message:String(value),access:i?["length","?0","0"]:[]
  }));
  return locales.concat(options.map(([value,n,isType],i)=>({
    value,i,ctor:isType?ctx.TypeError:ctx.RangeError,kind:"options",
    message:JSON.stringify(value),access:["length",...keys.slice(0,n)]
  })));
}

// The second realm invokes all original methods on the original primitive
// receiver. Monitor property reads by forwarding through transparent proxies.
export function observeAbrupt(ctx,script,path,plan) {
  const undo=[], seen=new Set(), emptyArguments=new Set();
  let index=0, phase="reference", reference, trace=[], events=[];
  const getRow=()=>plan.rows[index];
  const source=row=>ctx[row.kind+plan.suffix][row.i];
  const patch=(obj,k,hooks)=>hookNumberUnit(undo,obj,k,hooks,path);
  function operand(obj,log) {
    if(obj===null) return obj;
    return new Proxy(obj,{
      get(o,k,r) { log.push(k); return Reflect.get(o,k,r); },
      has(o,k) { log.push("?"+String(k)); return Reflect.has(o,k); }
    });
  }
  function observedArgs(args) {
    const row=getRow(), array=args[0];
    const option=row.kind==="options";
    assert.equal(args.length,option?2:1,path);
    assert.equal(args[option?1:0],source(row),path);
    if(array!==null) {
      assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(array),option?[]:row.value,path);
    } else assert.equal(row.value,null,path);
    if(option) {
      assert.ok(!emptyArguments.has(array),path);
      emptyArguments.add(array);
      const bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),Object.keys(row.value),path);
      for(const [k,value] of Object.entries(row.value))
        assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),
          {value,writable:true,enumerable:true,configurable:true},path);
    }
    return Array.from(args,x=>operand(x,trace));
  }
  function fail(error,direct) {
    const row=getRow();
    assert.deepEqual(trace,row.access,path);
    trace=[];
    assert.equal(Object.getPrototypeOf(error),row.ctor.prototype,path);
    assert.equal(error.constructor,row.ctor,path);
    assert.ok(!Object.hasOwn(error,"constructor"),path);
    assert.ok(!seen.has(error),path);
    seen.add(error);
    if(direct) reference=error;
    else assert.equal(error.constructor,reference.constructor,path);
    phase=direct?"diagnostic":"caught";
    throw error;
  }
  function text() {
    const row=getRow();
    const expected=row.kind==="options"?["stringify"]:row.value?
      ["valueOf","toString","join"]:[];
    assert.deepEqual(events,expected,path);
    events=[];
    return row.kind+" "+row.message+".";
  }
  try {
    patch(ctx.Intl,plan.owner,{
      construct(fn,args,target) {
        assert.equal(phase,"reference",path);
        assert.equal(target,ctx.Intl[plan.owner],path);
        const forwarded=observedArgs(args);
        phase="construct";
        try { Reflect.construct(fn,forwarded,target); } catch(e) { return fail(e,true); }
        assert.fail("Expected an abrupt Intl constructor in "+path);
      }
    });
    for(const [obj,key] of [[ctx.Object.prototype,"valueOf"],[ctx.Array.prototype,"toString"],
      [ctx.Array.prototype,"join"],[ctx.JSON,"stringify"]])
      patch(obj,key,{
        apply(fn,self,args) {
          const relevant=phase==="diagnostic"||phase==="assert";
          const json=key==="stringify";
          const mine=relevant&&(json?args[0]:self)===source(getRow());
          if(mine) {
            assert.equal(args.length,json?1:0,path);
            if(json) assert.equal(self,ctx.JSON,path);
            events.push(key);
          }
          const out=Reflect.apply(fn,self,args);
          if(mine) assert.equal(out,key==="valueOf"?self:getRow().message,path);
          return out;
        }
      });
    patch(ctx.assert,"notSameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"diagnostic",path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],reference,path);
        assert.equal(args[1],undefined,path);
        assert.equal(args[2],"Internal error: Expected exception was not thrown by Intl."+
          plan.owner+" for "+text(),path);
        const out=Reflect.apply(fn,self,args);
        phase="assert";
        return out;
      }
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],getRow().ctor,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[2],getRow().methodLabel+" didn't throw exception for "+text(),path);
        phase="intrinsic";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        index++;
        phase=index===plan.rows.length?"done":"reference";
        return out;
      }
    });
    for(const method of plan.methods)
      patch(method.proto,method.name,{
        apply(fn,self,args) {
          assert.equal(phase,"intrinsic",path);
          assert.equal(getRow().methodLabel,method.label,path);
          method.validate(self,args);
          const forwarded=observedArgs(args.slice(method.skip));
          phase="delegate";
          try {
            Reflect.apply(fn,self,[...args.slice(0,method.skip),...forwarded]);
          } catch(error) { return fail(error,false); }
          assert.fail("Expected abrupt completion of "+method.label);
        }
      });
    assert.equal(script.runInContext(ctx,{timeout:3400}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(index,plan.rows.length,path);
    assert.equal(seen.size,index*2,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}

export function traceIntlNumericAbrupt(ctx,script,path) {
  assert.ok(files.has(path),path);
  const big=path.includes("/BigInt/"), string=path.includes("/String/");
  const family=big?"BigInt":string?"String":"Number";
  const name=string?"localeCompare":"toLocaleString";
  const label=family+".prototype."+name;
  const rows=abruptRows(ctx,optionRows(string),string?compare:numeric);
  return observeAbrupt(ctx,script,path,{
    suffix:big?"Inputs":"",
    owner:string?"Collator":"NumberFormat",
    rows:rows.map(x=>({...x,methodLabel:label})),
    methods:[{proto:ctx[family].prototype,name,label,skip:string?1:0,
      validate(self,args) {
        assert.equal(self,big?0n:string?"":0,path);
        if(string) assert.equal(args[0],"",path);
      }}]
  });
}
