import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/RelativeTimeFormat/prototype/formatToParts/result-type.js","86a5ab20ba784180bfcd2dd6597ac59a07126d8148f390dd28692f9784d8647c"]
]);
export const intlRelativeResultSite=path=>pins.has(path);
export const intlRelativeResultProfile=path=>pins.has(path)?"intlRelativeResult":undefined;
export function intlRelativeResultMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,intlRelativeResultProfile(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.RelativeTimeFormat"],["propertyHelper.js"],
     ["assert.js","sta.js","propertyHelper.js"],["sloppy","strict"]],path);
}

const english=n=>[
  {type:"literal",value:"in "},
  {type:"integer",value:String(n),unit:"second"},
  {type:"literal",value:n===1?" second":" seconds"}
];
const flags={writable:true,enumerable:true,configurable:true};
function checkParts(ctx,parts,rows,path) {
  assert.ok(Array.isArray(parts),path);
  assert.equal(Object.getPrototypeOf(parts),ctx.Array.prototype,path);
  assert.equal(parts.length,rows.length,path);
  const seen=new Set([parts]);
  rows.forEach((row,i)=>{
    const obj=parts[i];
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
    assert.deepEqual(Reflect.ownKeys(obj),Object.keys(row),path);
    for(const [k,v] of Object.entries(row))
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),{value:v,...flags},path);
  });
}

export function preflightIntlRelativeResult(ctx,path) {
  assert.ok(pins.has(path),path);
  const f=new ctx.Intl.RelativeTimeFormat("en-US");
  const {locale,style,numeric,numberingSystem}=f.resolvedOptions();
  assert.deepEqual([locale,style,numeric,numberingSystem],["en-US","long","always","latn"],path);
  for(const n of [1,5]) checkParts(ctx,f.formatToParts(n,"second"),english(n),path);
}

export function traceIntlRelativeResult(ctx,script,path) {
  assert.ok(pins.has(path),path);
  const undo=[], rows=english(3), events=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const proto=ctx.Intl.RelativeTimeFormat.prototype;
  const same=(v,message)=>events.push(["same",v,message]);
  events.push(["new"]);
  same("function","formatToParts should be supported");
  events.push(["call"]);
  same(ctx.Array.prototype,"parts: prototype");
  same(true,"parts: isArray");
  same(3,"parts: length");
  rows.forEach((row,i)=>{
    same(ctx.Object.prototype,`parts[${i}]: prototype`);
    for(const [key,value] of Object.entries(row)) events.push(["probe",i,key,value]);
  });
  let cursor=0,inside=false,instance,parts,ids,count=0;
  function pop(want) {
    const [kind,...rest]=events[cursor++]||[];
    assert.equal(kind,want,path);
    return rest;
  }
  try {
    hook(ctx.Intl,"RelativeTimeFormat",{construct(fn,args,target) {
      pop("new");
      assert.equal(target,ctx.Intl.RelativeTimeFormat,path);
      assert.deepEqual(Array.from(args),["en-US"],path);
      instance=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(instance),proto,path);
      return instance;
    }});
    hook(proto,"formatToParts",{apply(fn,self,args) {
      pop("call");
      assert.equal(self,instance,path);
      assert.deepEqual(Array.from(args),[3,"second"],path);
      parts=Reflect.apply(fn,self,args);
      checkParts(ctx,parts,rows,path);
      ids=Array.from(parts);
      return parts;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      if(!inside) {
        const [value,comment]=pop("same");
        assert.equal(args.length,3,path);
        assert.equal(args[0],value,path);
        assert.equal(args[1],value,path);
        assert.equal(args[2],comment,path);
      }
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx,"verifyProperty",{apply(fn,self,args) {
      const [i,k,v]=pop("probe");
      assert.equal(args.length,3,path);
      assert.equal(args[0],ids[i],path);
      assert.equal(parts[i],ids[i],path);
      assert.equal(args[1],k,path);
      const expected={value:v,...flags};
      assert.deepEqual({...args[2]},expected,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(ids[i],k),expected,path);
      const seen=[];
      const observed=new Proxy(ids[i],{
        set(t,key,next) { seen.push(["write",key,next]); return Reflect.set(t,key,next,t); },
        deleteProperty(t,key) { seen.push(["delete",key]); return Reflect.deleteProperty(t,key); }
      });
      inside=true;
      try {
        const ok=Reflect.apply(fn,self,[observed,k,args[2]]);
        assert.equal(ok,true,path);
        assert.deepEqual(seen,[["write",k,"unlikelyValue"],["write",k,v],["delete",k]],path);
        assert.deepEqual(Reflect.ownKeys(ids[i]),Object.keys(rows[i]).slice(Object.keys(rows[i]).indexOf(k)+1),path);
        assert.equal(parts.length,3,path);
        ids.forEach((obj,j)=>assert.equal(parts[j],obj,path));
        count++;
        return ok;
      } finally { inside=false; }
    }});
    assert.equal(script.runInContext(ctx,{timeout:2250}),true,path);
    assert.equal(cursor,events.length,path);
    assert.equal(count,7,path);
    for(const obj of ids) assert.deepEqual(Reflect.ownKeys(obj),[],path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
