import assert from "node:assert/strict";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";
import {checkSignPieces} from "./intl-sign.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/formatToParts/main.js","a905d885f393fe8ea517c55f7849f6624edabe280163cfc1f0b655e5988f85fc"]
]);

export const intlNumberRebuildSite=path=>paths.has(path);
export const intlNumberRebuildProfile=path=>paths.has(path)?"intlNumberRebuild":undefined;
export function intlNumberRebuildMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlNumberRebuildProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function schedule() {
  const first=123456.789, second=0.123, currency={style:"currency",currency:"EUR"};
  const de=(o,n)=>[["de"],o,n];
  return [[],["pl"],[["pl"]],[[]],de(undefined,0),de(undefined,-10),
    de(undefined,25324234235),de(undefined,first),de({style:"percent"},second),
    de(currency,first),de({...currency,currencyDisplay:"code"},first),de({useGrouping:true},first),
    de({useGrouping:false},first),de({minimumIntegerDigits:2},second),de({minimumFractionDigits:6},second),
    de({maximumFractionDigits:1},second),de({maximumSignificantDigits:3},first),
    de({maximumSignificantDigits:5},first)];
}

function project(ctx,parts,path,seen) {
  const records=Array.from(parts,p=>{
    assert.equal(typeof p.type,"string",path);
    assert.equal(typeof p.value,"string",path);
    return [p.type,p.value];
  });
  checkSignPieces(ctx,parts,records,path,seen);
  return records.map(r=>r[1]);
}

export function preflightIntlNumberRebuild(ctx,path) {
  assert.ok(paths.has(path),path);
  for(const [l,o,v] of [[undefined,undefined,undefined],
      [["de"],{style:"currency",currency:"EUR"},-15.4]]) {
    const nf=new ctx.Intl.NumberFormat(l,o);
    assert.equal(project(ctx,nf.formatToParts(v),path).join(""),nf.format(v),path);
  }
}

// Install shadow methods only on the two fresh arrays consumed by reduce.
// Patching the realm's Array.prototype would also intercept locale and
// diagnostic coercions, including the message's implicit Array#join.
function watchArray(undo,path,arr,key,apply) {
  assert.equal(Object.hasOwn(arr,key),false,path);
  Object.defineProperty(arr,key,{configurable:true,value:new Proxy(arr[key],{apply})});
  undo.unshift(()=>assert.equal(Reflect.deleteProperty(arr,key),true,path));
}

export function traceIntlNumberRebuild(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const todo=schedule(), seen=new Set(), undo=[];
  const hook=(obj,key,traps)=>hookNumberUnit(undo,obj,key,traps,path);
  const proto=ctx.Intl.NumberFormat.prototype, fmt=Object.getOwnPropertyDescriptor(proto,"format");
  let count=0, phase="new", nf, text, parts, values;
  function step(from,to) {
    assert.equal(phase,from,`${path} case ${count}`);
    phase=to;
  }
  function reduce(fn,self,args) {
    step("reduce","map");
    assert.equal(args.length,1,path);
    assert.equal(args[0],parts,path);
    watchArray(undo,path,parts,"map",(map,src,call)=>{
      step("map","callback");
      assert.equal(src,parts,path);
      assert.equal(call.length,1,path);
      let n=0;
      const callback=new Proxy(call[0],{apply(get,t,x) {
        assert.equal(x.length,3,path);
        assert.equal(x[0],src[n],path);
        assert.equal(x[1],n,path);
        assert.equal(x[2],src,path);
        const out=Reflect.apply(get,t,x);
        assert.equal(out,values[n++],path);
        return out;
      }});
      const rel=Reflect.apply(map,src,[callback]);
      assert.equal(n,src.length,path);
      assert.ok(Array.isArray(rel)&&!seen.has(rel),path);
      seen.add(rel);
      assert.equal(Object.getPrototypeOf(rel),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(rel),values,path);
      step("callback","join");
      watchArray(undo,path,rel,"join",(join,t,x)=>{
        step("join","joined");
        assert.equal(t,rel,path);
        assert.deepEqual(Array.from(x),[""],path);
        const out=Reflect.apply(join,t,x);
        assert.equal(out,text,path);
        return out;
      });
      return rel;
    });
    const out=Reflect.apply(fn,self,args);
    step("joined","assert");
    assert.equal(out,text,path);
    return out;
  }
  try {
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      step("new","get");
      assert.ok(count<todo.length,path);
      if(count===0) hook(ctx,"reduce",{apply:reduce});
      const [locale,config]=todo[count], [l,b]=args;
      assert.equal(args.length,2,path);
      if(Array.isArray(locale)) {
        assert.ok(Array.isArray(l),path);
        assert.equal(Object.getPrototypeOf(l),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(l),locale,path);
      } else assert.equal(l,locale,path);
      if(config===undefined) {
        assert.equal(b,undefined,path);
        nf=Reflect.construct(fn,args,target);
      } else {
        const {options,check}=unitOptions(ctx,path,b,config);
        nf=Reflect.construct(fn,[l,options],target);
        check();
      }
      assert.equal(Object.getPrototypeOf(nf),proto,path);
      assert.ok(!seen.has(nf),path);
      seen.add(nf);
      return nf;
    }});
    Object.defineProperty(proto,"format",{...fmt,get:new Proxy(fmt.get,{apply(fn,self,args) {
      step("get","format");
      assert.equal(self,nf,path);
      assert.equal(args.length,0,path);
      return new Proxy(Reflect.apply(fn,self,args),{apply(bound,t,x) {
        step("format","parts");
        assert.equal(t,nf,path);
        assert.deepEqual(Array.from(x),[todo[count][2]],path);
        text=Reflect.apply(bound,t,x);
        assert.equal(typeof text,"string",path);
        return text;
      }});
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",fmt));
    hook(proto,"formatToParts",{apply(fn,self,args) {
      step("parts","reduce");
      assert.equal(self,nf,path);
      assert.deepEqual(Array.from(args),[todo[count][2]],path);
      parts=Reflect.apply(fn,self,args);
      values=project(ctx,parts,path,seen);
      assert.equal(values.join(""),text,path);
      return parts;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      step("assert","new");
      const [l,o,v]=todo[count++];
      const message=`Expected the same value for value ${v},\n     locales: ${l} and options: ${o}`;
      assert.deepEqual(Array.from(args),[text,text,message],path);
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(phase,"new",path);
    assert.equal(count,todo.length,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
