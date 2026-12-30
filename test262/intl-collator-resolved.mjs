import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/Collator/prototype/resolvedOptions/basic.js","90b56dadee7ebd98908f83fa04209becc5e366c4b5072f37568a39f59f7e0f12"]
]);
export const intlCollatorResolvedSite=path=>paths.has(path);
export function intlCollatorResolvedProfile(path) {
  if (paths.has(path)) return "intlCollatorResolved";
}
export function intlCollatorResolvedMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlCollatorResolved",path);
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const includes=["testIntl.js","propertyHelper.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const required=["locale","usage","sensitivity","ignorePunctuation","collation"];
const flags={writable:true,enumerable:true,configurable:true};
const optional={numeric:[true,false],caseFirst:["upper","lower","false"]};

function inspect(ctx,record,path) {
  assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
  const ks=[...required];
  for(const [k,choices] of Object.entries(optional)) if(Object.hasOwn(record,k)) {
    ks.push(k);
    assert.ok(choices.includes(record[k]),path);
  }
  assert.deepEqual(Reflect.ownKeys(record),ks,path);
  for(const k of ks) assert.deepEqual(Object.getOwnPropertyDescriptor(record,k),
    {...flags,value:record[k]},path);
  assert.match(record.locale,/^(?:ab|af|de|en|ff|fr|pt|th|zu)(?:-(?:BR|CA|CD|RT|TH|US))?$/,path);
  assert.equal(record.usage,"sort",path);
  assert.equal(record.sensitivity,"variant",path);
  assert.equal(record.ignorePunctuation,false,path);
  assert.equal(record.collation,"default",path);
  return {...record};
}
function environment(ctx,path) {
  assert.ok(paths.has(path),path);
  const data=inspect(ctx,new ctx.Intl.Collator().resolvedOptions(),path);
  assert.equal(ctx.isCanonicalizedStructurallyValidLanguageTag(data.locale),true,path);
  return data;
}
const checks=data=>13+2*(Object.keys(data).length-required.length);
export const preflightIntlCollatorResolved=(ctx,path)=>{
  const data=environment(ctx,path);
  return {count:checks(data),completion:Object.hasOwn(data,"caseFirst")?true:undefined};
};

export function traceIntlCollatorResolved(ctx,script,path) {
  const data=environment(ctx,path), undo=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const instances=[], records=[], C=ctx.Intl.Collator;
  let checked=0, step=0, inside=false, saved;
  const plan=[
    ["identity"],["allCollations"],["tag"],["assert",true,"Invalid locale: "+data.locale],
    ["sameValue","sort","sort"],["sameValue","variant","variant"],["sameValue",false,false],
    ["notSameValue","default","search"],["notSameValue","default","standard"],
    ["notSameValue",0,-1,"Invalid collation: default"],
    ...required.map(k=>["verifyProperty",k])
  ];
  for(const [k,choices] of Object.entries(optional)) if(Object.hasOwn(data,k)) {
    plan.push(["notSameValue",choices.indexOf(data[k]),-1],["verifyProperty",k]);
  }
  function watch(obj,k,check) {
    hook(obj,k,{apply(fn,self,args) {
      if(inside) return Reflect.apply(fn,self,args);
      inside=true;
      try {
        assert.equal(records.length,2,path);
        const [event,...expected]=plan[step++];
        const out=check(fn,self,args,event,expected);
        if(event!=="allCollations"&&event!=="tag") checked++;
        return out;
      } finally {inside=false;}
    }});
  }
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.Collator,path);
      assert.equal(args.length,0,path);
      assert.equal(instances.length,records.length,path);
      const instance=Reflect.construct(fn,args,target);
      assert.ok(!instances.includes(instance),path);
      instances.push(instance);
      return instance;
    }});
    hook(C.prototype,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(self,instances[records.length],path);
      const value=Reflect.apply(fn,self,args);
      assert.deepEqual(inspect(ctx,value,path),data,path);
      assert.ok(!records.includes(value),path);
      records.push(value);
      if(records.length===2) saved=Object.getOwnPropertyDescriptors(value);
      return value;
    }});
    for(const k of ["sameValue","notSameValue"]) watch(ctx.assert,k,(fn,self,args,event,expected)=>{
      if(event==="identity") {
        assert.equal(k,"notSameValue",path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],records[1],path);
        assert.equal(args[1],records[0],path);
        assert.equal(args[2],"resolvedOptions returned the same object twice.",path);
      } else {
        assert.equal(event,k,path);
        assert.deepEqual(Array.from(args),expected,path);
      }
      return Reflect.apply(fn,self,args);
    });
    watch(ctx,"allCollations",(fn,self,args,event)=>{
      assert.equal(event,"allCollations",path);
      assert.equal(args.length,0,path);
      const values=Reflect.apply(fn,self,args);
      assert.ok(Array.isArray(values),path);
      assert.equal(values.length,19,path);
      assert.ok(Array.from(values).every(x=>typeof x==="string"),path);
      return values;
    });
    watch(ctx,"isCanonicalizedStructurallyValidLanguageTag",(fn,self,args,event)=>{
      assert.equal(event,"tag",path);
      assert.deepEqual(Array.from(args),[data.locale],path);
      const ok=Reflect.apply(fn,self,args);
      assert.equal(ok,true,path);
      return ok;
    });
    watch(ctx,"assert",(fn,self,args,event,expected)=>{
      assert.equal(event,"assert",path);
      assert.deepEqual(Array.from(args),expected,path);
      return Reflect.apply(fn,self,args);
    });
    watch(ctx,"verifyProperty",(fn,self,args,event,[k])=>{
      assert.equal(event,"verifyProperty",path);
      assert.equal(args.length,3,path);
      const [o,key,desc]=args;
      assert.equal(o,records[0],path);
      assert.equal(key,k,path);
      assert.equal(desc,ctx.dataPropertyDesc,path);
      assert.deepEqual({...desc},flags,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(o,key),{...flags,value:data[k]},path);
      const events=[];
      const observer=new Proxy(o,{
        set(target,key,v) {
          events.push(["write",key,v]);
          return Reflect.set(target,key,v,target);
        },
        deleteProperty(target,key) {
          events.push(["delete",key]);
          return Reflect.deleteProperty(target,key);
        }
      });
      const result=Reflect.apply(fn,self,[observer,k,desc]);
      assert.equal(result,true,path);
      assert.deepEqual(events,[
        ["write",k,"unlikelyValue"],["write",k,data[k]],["delete",k]
      ],path);
      assert.equal(Object.hasOwn(o,k),false,path);
      assert.deepEqual(Object.getOwnPropertyDescriptors(records[1]),saved,path);
      return result;
    });
    const completion=script.runInContext(ctx,{timeout:2800});
    assert.equal(completion,Object.hasOwn(data,"caseFirst")?true:undefined,path);
    assert.equal(checked,checks(data),path);
    assert.equal(step,plan.length,path);
    assert.equal(instances.length,2,path);
    assert.equal(records.length,2,path);
    assert.deepEqual(Reflect.ownKeys(records[0]),[],path);
    assert.deepEqual(Object.getOwnPropertyDescriptors(records[1]),saved,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
