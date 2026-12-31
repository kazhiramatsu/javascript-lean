import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/related-year-zh.js","6872bc3b8dfcd352a38e71c086d068ea34cde487d448503038d37b9747f8aef9"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/related-year-zh.js","f0aefb4043cbd351b5531bf8ba9f2e58f774eff59ddf934a0d364ffcda2a0cb3"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/related-year.js","d249a8b8c164ee65e3177a268d2dc4833ff665b5722ac3053976061283444b07"]
]);
const [whole,parts,count]=files.keys();
const profileFor=path=>path===whole?"intlLunarCycle":path===parts?"intlLunarCycleParts":"intlLunarCycleCount";
export const intlLunarCycleSite=path=>files.has(path);
export function intlLunarCycleMetadata(row,profile){
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,profileFor(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],path===whole?["Array.prototype.includes"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
const tag=path=>path===count?"en-u-ca-chinese":"zh-u-ca-chinese";
const options=()=>({year:"numeric"});
const data=value=>({value,writable:true,enumerable:true,configurable:true});
const ms=Date.UTC(2019,5,1);
const expected=[{type:"relatedYear",value:"2019"},{type:"yearName",value:"己亥"},{type:"literal",value:"年"}];
const choices=()=>[expected.map(x=>x.value).join(""),expected.slice(1).map(x=>x.value).join("")];
function resolved(f,path) {
  const o=f.resolvedOptions();
  assert.deepEqual([o.calendar,o.timeZone,o.numberingSystem],["chinese","UTC","latn"],path);
}
function record(ctx,value,path){
  assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(value),["type","value"],path);
  for(const k of ["type","value"]){
    assert.equal(typeof value[k],"string",path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,k),data(value[k]),path);
  }
  return {type:value.type,value:value.value};
}
function projected(ctx,xs,path){
  assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
  const list=Array.from({length:xs.length},(_,i)=>record(ctx,xs[i],path));
  if(path===count) assert.deepEqual(list.map(p=>p.type),["relatedYear","literal","yearName","literal"],path);
  else assert.deepEqual(list,list.length<=2?expected.slice(1):expected,path);
  return list;
}
export function preflightIntlLunarCycle(ctx,path){
  const f=new ctx.Intl.DateTimeFormat(tag(path),options());
  resolved(f,path);
  const d=path===count?new ctx.Date():new ctx.Date(2019,5,1);
  if(path!==count) assert.equal(d.getTime(),ms,path);
  const items=projected(ctx,f.formatToParts(d),path);
  if(path!==count) assert.equal(f.format(d),items.map(x=>x.value).join(""),path);
}

export function observeIntlLunarCycle(row,script,ctx){
  const {path}=row;
  intlLunarCycleMetadata(row,profileFor(path));
  preflightIntlLunarCycle(ctx,path);
  const fp=ctx.Intl.DateTimeFormat.prototype,undo=[];
  const hook=(o,k,trap)=>hookNumberUnit(undo,o,k,trap,path);
  let formatter,date,actual,records,expectedShift;
  let invoked=0,conversions=0,checks=0,visits=0,entered=0,present=0,included=0;
  function render(fn,self,args){
    assert.equal(invoked++,0,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],date,path);
    assert.equal(self,formatter,path);
    actual=Reflect.apply(fn,self,args);
    assert.equal(conversions,2,path);
    if(path===whole) assert.ok(choices().includes(actual),path);
    else records=projected(ctx,actual,path);
    return actual;
  }
  try{
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target){
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(formatter,undefined,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],tag(path),path);
      const p=checkedDateOptions(ctx,path,args[1],options());
      formatter=Reflect.construct(fn,[tag(path),p.proxy],target);
      p.at(dateOptionKeys.length);
      resolved(formatter,path);
      return formatter;
    }});
    hook(ctx,"Date",{construct(fn,args,target){
      assert.equal(target,ctx.Date,path);
      assert.ok(formatter,path);
      assert.equal(date,undefined,path);
      assert.deepEqual(Array.from(args),path===count?[]:[2019,5,1],path);
      date=Reflect.construct(fn,args,target);
      assert.ok(Number.isSafeInteger(date.getTime())&&Math.abs(date.getTime())<=8640000000000000,path);
      if(path!==count) assert.equal(date.getTime(),ms,path);
      return date;
    }});
    for(const key of [ctx.Symbol.toPrimitive,"valueOf"]) hook(ctx.Date.prototype,key,{apply(fn,self,args){
      assert.equal(self,date,path);
      const hint=conversions++===0;
      assert.equal(key,hint?ctx.Symbol.toPrimitive:"valueOf",path);
      assert.deepEqual(Array.from(args),hint?["number"]:[],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,date.getTime(),path);
      return result;
    }});
    if(path===whole){
      const desc=Object.getOwnPropertyDescriptor(fp,"format");
      const get=new Proxy(desc.get,{apply(fn,self,args){
        assert.equal(self,formatter,path);
        assert.equal(args.length,0,path);
        assert.equal(present++,0,path);
        return new Proxy(Reflect.apply(fn,self,args),{apply:render});
      }});
      Object.defineProperty(fp,"format",{...desc,get});
      undo.unshift(()=>Object.defineProperty(fp,"format",desc));
      hook(ctx.Array.prototype,"includes",{apply(fn,self,args){
        assert.equal(included++,0,path);
        assert.deepEqual(Array.from(self),choices(),path);
        assert.deepEqual(Array.from(args),[actual],path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,true,path);
        return result;
      }});
      hook(ctx,"assert",{apply(fn,self,args){
        assert.equal(included,1,path);
        assert.deepEqual(Array.from(args),[true],path);
        checks++;
        return Reflect.apply(fn,self,args);
      }});
    }else{
      hook(fp,"formatToParts",{apply:render});
      if(path===parts){
        hook(ctx.Array,"isArray",{apply(fn,self,args){
          if(args[0]!==actual||!actual) return Reflect.apply(fn,self,args);
          assert.equal(present++,0,path);
          assert.equal(args.length,1,path);
          assert.equal(self,ctx.Array,path);
          const result=Reflect.apply(fn,self,args);
          assert.equal(result,true,path);
          return result;
        }});
        hook(ctx.Array.prototype,"shift",{apply(fn,self,args){
          assert.equal(actual.length,2,path);
          assert.equal(expectedShift,undefined,path);
          assert.equal(args.length,0,path);
          assert.deepEqual(Array.from(self,x=>record(ctx,x,path)),expected,path);
          const first=self[0],value=Reflect.apply(fn,self,args);
          assert.equal(value,first,path);
          assert.deepEqual(Array.from(self,x=>record(ctx,x,path)),expected.slice(1),path);
          expectedShift=self;
          return value;
        }});
      }
      hook(ctx.Array.prototype,"forEach",{apply(fn,self,args){
        if(self!==actual) return Reflect.apply(fn,self,args);
        assert.equal(entered++,0,path);
        assert.equal(args.length,1,path);
        const callback=new Proxy(args[0],{apply(cb,that,values){
          const i=visits++;
          assert.equal(values.length,3,path);
          assert.equal(values[0],self[i],path);
          assert.equal(values[1],i,path);
          assert.equal(values[2],self,path);
          const out=Reflect.apply(cb,that,values);
          assert.equal(out,undefined,path);
          assert.equal(checks,path===parts?2*visits+1:0,path);
          return out;
        }});
        return Reflect.apply(fn,self,[callback]);
      }});
      hook(ctx.assert,"sameValue",{apply(fn,self,args){
        assert.equal(self,ctx.assert,path);
        if(path===count){
          assert.equal(visits,4,path);
          assert.deepEqual(Array.from(args),[true,true],path);
        }else if(checks===0){
          assert.equal(present,1,path);
          assert.deepEqual(Array.from(args),[true,true,"actual is Array"],path);
        }else{
          const i=Math.floor((checks-1)/2),k=checks%2===1?"type":"value";
          assert.equal(visits,i+1,path);
          const v=records[i][k];
          assert.deepEqual(Array.from(args),[v,v,"actual["+i+"]."+k+" should be "+v],path);
        }
        checks++;
        return Reflect.apply(fn,self,args);
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:5500}),undefined,path);
    assert.deepEqual([invoked,conversions,present,entered,included],
      [1,2,path===count?0:1,path===whole?0:1,path===whole?1:0],path);
    assert.equal(visits,path===whole?0:records.length,path);
    assert.equal(!!expectedShift,path===parts&&actual.length===2,path);
    assert.equal(checks,path===whole?1:path===count?2:visits*2+1,path);
    return checks;
  }finally{for(const restore of undo) restore();}
}
