import { observeZoneFailure } from "./intl-named-zone.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatToParts/era.js","90e53949e1ba1da401c94706a73ad05526bb4dbf243463ce42c5c4c94f832794"]
]);
export const intlCivilEraSite=path=>files.has(path);
export function intlCivilEraMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlCivilEra",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Era-monthcode"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const intlCivilEraMessage="islamic-civil eras (AH,AH) should be unique Expected SameValue(«1», «2») to be true";
const inputs=[[-100,"101","Before Christ"],[2025,"2025","Anno Domini"],[600,"-22","AH"],[2025,"1446","AH"]];
const calendars=["gregory","islamic-civil"];
const eraList=i=>inputs.slice(2*i,2*i+2).map(a=>a[2]);
const options=i=>({calendar:calendars[i],era:"long",year:"numeric"});
const data=value=>({value,enumerable:true,writable:true,configurable:true});

function fails(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:6500}),e=>
    Object.getPrototypeOf(e)===ctx.Test262Error.prototype&&e.message===intlCivilEraMessage&&
    (!origin||origin()===e),path);
}

export function observeIntlCivilEra(row,script,fresh) {
  intlCivilEraMetadata(row,"intlCivilEra");
  const {path}=row;
  const prior=fresh();
  fails(prior,script,path);
  const ctx=fresh(),fp=ctx.Intl.DateTimeFormat.prototype,undo=[];
  assert.notEqual(prior,ctx,path);
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  const queue=[],formats=new Set();
  let index=0,group=0,state="formatter",checks=0,scans=0;
  let df,date,parts,list,set,size,caught;
  const step=(from,to)=>{
    assert.equal(state,from,path+" "+index+" "+group);
    state=to;
  };
  function assertCall(key,fn,self,args) {
    const record=queue.shift();
    assert.ok(record,path);
    const [kind,...values]=record;
    assert.equal(kind,key,path);
    assert.equal(args.length,values.length,path);
    for(let i=0;i<values.length;i++) assert.equal(args[i],values[i],path);
    if(state==="unique"&&group===1){
      assert.equal(checks,21,path);
      try{Reflect.apply(fn,self,args);}catch(e){caught=e;state="failed";throw e;}
      assert.fail(path+" unexpected unique era values");
    }
    const result=Reflect.apply(fn,self,args);
    checks++;
    if(queue.length===0){
      if(state==="era-assert") state="push";
      else if(state==="text-assert") state="year";
      else if(state==="year-assert") {
        index++;
        state=index%2===0?"set":"date";
      }else {
        step("unique","formatter");
        group++;
        list=undefined;
      }
    }
    return result;
  }
  try{
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target){
      step("formatter","date");
      assert.ok(group<2,path);
      assert.equal(args.length,2,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args[0],"en",path);
      const audit=checkedDateOptions(ctx,path,args[1],options(group));
      df=Reflect.construct(fn,["en",audit.proxy],target);
      audit.at(dateOptionKeys.length);
      const o=df.resolvedOptions();
      assert.deepEqual([o.calendar,o.timeZone,o.numberingSystem],[calendars[group],"UTC","latn"],path);
      return df;
    }});
    hook(ctx,"Date",{construct(fn,args,target){
      step("date","fullYear");
      assert.equal(target,ctx.Date,path);
      assert.deepEqual(Array.from(args),[0],path);
      date=Reflect.construct(fn,args,target);
      assert.equal(date.getTime(),0,path);
      return date;
    }});
    for(const k of ["setFullYear","setHours"]) hook(ctx.Date.prototype,k,{apply(fn,self,args){
      const [iso]=inputs[index],year=k==="setFullYear";
      if(year) step("fullYear","hours"); else step("hours","parts");
      assert.equal(self,date,path);
      assert.deepEqual(Array.from(args),year?[iso,5,15]:[0,0,0,0],path);
      const n=Reflect.apply(fn,self,args);
      assert.equal(n,Date.UTC(iso,5,15),path);
      assert.equal(date.getTime(),n,path);
      return n;
    }});
    hook(fp,"formatToParts",{apply(fn,self,args){
      step("parts","era");
      assert.equal(self,df,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],date,path);
      const [,yr,era]=inputs[index];
      parts=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(parts),ctx.Array.prototype,path);
      assert.equal(parts.length,3,path);
      for(let i=0;i<3;i++){
        const p=parts[i];
        assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(p),["type","value"],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(p,"type"),data(["year","literal","era"][i]),path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(p,"value"),data([yr," ",era][i]),path);
      }
      return parts;
    }});
    hook(ctx.Array.prototype,"find",{apply(fn,self,args){
      if(self!==parts) return Reflect.apply(fn,self,args);
      const first=state==="era",slot=first?2:0;
      step(first?"era":"year",first?"era-assert":"year-assert");
      assert.equal(args.length,1,path);
      let n=0;
      const pred=new Proxy(args[0],{apply(cb,that,xs){
        const i=n++;
        assert.equal(xs.length,3,path);
        assert.equal(xs[0],parts[i],path);
        assert.equal(xs[1],i,path);
        assert.equal(xs[2],parts,path);
        const answer=Reflect.apply(cb,that,xs);
        assert.equal(answer,i===slot,path);
        return answer;
      }});
      const value=Reflect.apply(fn,self,[pred]);
      assert.equal(value,parts[slot],path);
      assert.equal(n,slot+1,path);
      scans+=n;
      const context=calendars[group]+" ISO "+inputs[index][0];
      queue.push(["notSameValue",value,undefined,"Format of "+context+" should have "+(first?"era":"year")+" part"]);
      if(first) queue.push(["sameValue","string","string","Era format of "+context+" should be a string"],
        ["assert",true,"Era format of "+context+" should not be empty"]);
      return value;
    }});
    hook(ctx.Array.prototype,"push",{apply(fn,self,args){
      if(state!=="push") return Reflect.apply(fn,self,args);
      step("push","getter");
      if(!list) list=self;
      assert.equal(self,list,path);
      assert.equal(list.length,index%2,path);
      assert.deepEqual(Array.from(args),[inputs[index][2]],path);
      return Reflect.apply(fn,self,args);
    }});
    const desc=Object.getOwnPropertyDescriptor(fp,"format");
    const get=new Proxy(desc.get,{apply(fn,self,args){
      step("getter","format");
      assert.equal(self,df,path);
      assert.equal(args.length,0,path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(formats.has(value),index%2===1,path);
      formats.add(value);
      return new Proxy(value,{apply(call,that,a){
        step("format","includes");
        assert.equal(that,df,path);
        assert.equal(a.length,1,path);
        assert.equal(a[0],date,path);
        const result=Reflect.apply(call,that,a);
        assert.equal(result,inputs[index][1]+" "+inputs[index][2],path);
        return result;
      }});
    }});
    Object.defineProperty(fp,"format",{...desc,get});
    undo.unshift(()=>Object.defineProperty(fp,"format",desc));
    hook(ctx.String.prototype,"includes",{apply(fn,self,args){
      step("includes","text-assert");
      const [,year,era]=inputs[index];
      assert.equal(self,year+" "+era,path);
      assert.deepEqual(Array.from(args),[era],path);
      const v=Reflect.apply(fn,self,args);
      assert.equal(v,true,path);
      queue.push(["assert",true,self+" should include "+era+" era"]);
      return v;
    }});
    const sp=ctx.Set.prototype;
    hook(ctx,"Set",{construct(fn,args,target){
      step("set","size");
      assert.equal(target,ctx.Set,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],list,path);
      assert.deepEqual(Array.from(list),eraList(group),path);
      set=Reflect.construct(fn,args,target);
      return set;
    }});
    const field=Object.getOwnPropertyDescriptor(sp,"size");
    const sizeGet=new Proxy(field.get,{apply(fn,self,args){
      step("size","join");
      assert.equal(self,set,path);
      assert.equal(args.length,0,path);
      size=Reflect.apply(fn,self,args);
      assert.equal(size,group===0?2:1,path);
      return size;
    }});
    Object.defineProperty(sp,"size",{...field,get:sizeGet});
    undo.unshift(()=>Object.defineProperty(sp,"size",field));
    hook(ctx.Array.prototype,"join",{apply(fn,self,args){
      if(self!==list) return Reflect.apply(fn,self,args);
      step("join","unique");
      assert.deepEqual(Array.from(args),[","],path);
      const joined=Reflect.apply(fn,self,args);
      assert.equal(joined,eraList(group).join(","),path);
      queue.push(["sameValue",size,2,calendars[group]+" eras ("+joined+") should be unique"]);
      return joined;
    }});
    for(const key of ["sameValue","notSameValue"]) hook(ctx.assert,key,{apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      return assertCall(key,fn,self,args);
    }});
    hook(ctx,"assert",{apply(fn,self,args){return assertCall("assert",fn,self,args);}});
    fails(ctx,script,path,()=>caught);
    assert.deepEqual([state,index,group,checks,scans,formats.size,queue.length],
      ["failed",4,1,21,16,2,0],path);
    return 1;
  }finally{for(const restore of undo) restore();}
}

export function checkIntlCivilEra(row,source,harness) {
  return observeZoneFailure(row,source,harness,observeIntlCivilEra);
}
