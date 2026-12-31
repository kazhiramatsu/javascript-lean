import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatToParts/lunisolar-leap-months.js","d78ed7259009f8e400c510ed176f30bde14f12d8d872b6680e742a43021f617b"]
]);
export const intlLunarMonthSite=path=>files.has(path);
export function intlLunarMonthMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlLunarMonth",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Era-monthcode"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const cells=[
 ["chinese",2020,4,23,"relatedYear"],["chinese",2019,4,15,"relatedYear"],
 ["dangi",2020,4,23,"relatedYear"],["dangi",2019,4,15,"relatedYear"],
 ["hebrew",2024,2,15,"year"],["hebrew",2023,2,15,"year"]
];
const tag=i=>"en-u-ca-"+cells[i][0];
const opts=()=>({year:"numeric",month:"long",day:"numeric"});
const field=(type,value)=>({type,value});
const literal=s=>field("literal",s);
const data=value=>({value,enumerable:true,writable:true,configurable:true});
function partition(i) {
  const leap=i%2===0;
  if(i<4) return [field("month",leap?"Fourth Monthbis":"Fourth Month"),literal(" "),
    field("day",leap?"1":"11"),literal(", "),field("relatedYear",leap?"2020":"2019"),literal("("),
    field("yearName",leap?"geng-zi":"ji-hai"),literal(")")];
  return [field("day",leap?"5":"22"),literal(" "),field("month",leap?"Adar II":"Adar"),
    literal(" "),field("year",leap?"5784":"5783")];
}
function shape(ctx,xs,target,path) {
  assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
  assert.equal(xs.length,target.length,path);
  assert.deepEqual(Reflect.ownKeys(xs),target.map((_,i)=>String(i)).concat("length"),path);
  for(let i=0;i<target.length;i++) {
    const x=xs[i],ref=target[i];
    assert.deepEqual(Object.getOwnPropertyDescriptor(xs,i),data(x),path);
    assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(x),Object.keys(ref),path);
    for(const k of Object.keys(ref)) assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),data(ref[k]),path);
  }
}
function resolved(fmt,c,path) {
  const o=fmt.resolvedOptions();
  assert.deepEqual([o.calendar,o.timeZone,o.numberingSystem],[c,"UTC","latn"],path);
}

export function preflightIntlLunarMonth(ctx,path) {
  for(let i=0;i<cells.length;i++) {
    const f=new ctx.Intl.DateTimeFormat(tag(i),opts());
    resolved(f,cells[i][0],path);
    const d=new ctx.Date(...cells[i].slice(1,4));
    assert.equal(d.getTime(),Date.UTC(...cells[i].slice(1,4)),path);
    shape(ctx,f.formatToParts(d),partition(i),path);
    assert.equal(f.format(d),partition(i).map(x=>x.value).join(""),path);
  }
}
export function observeIntlLunarMonth(row,script,ctx) {
  const {path}=row;
  intlLunarMonthMetadata(row,"intlLunarMonth");
  preflightIntlLunarMonth(ctx,path);
  const undo=[],queue=[],traces=[],seen=new Set();
  const hook=(obj,k,h)=>hookNumberUnit(undo,obj,k,h,path);
  const fp=ctx.Intl.DateTimeFormat.prototype,desc=Object.getOwnPropertyDescriptor(fp,"format");
  let list,fmt,d,xs,mapped,formatted,probe;
  let index=0,conversions=0,scans=0,maps=0,checks=0,finds=0;
  const fresh=x=>{assert.ok(!seen.has(x),path);seen.add(x);};
  try {
    hook(ctx.Array.prototype,ctx.Symbol.iterator,{apply(fn,self,args) {
      const raw=Reflect.apply(fn,self,args);
      if(!list&&self.length===6&&Array.isArray(self[0])&&self[0][0]==="chinese") list=self;
      if(!list||self!==list&&self!==list[index]) return raw;
      const outer=self===list,t={n:0,close:0};
      traces.push(t);
      return new Proxy(raw,{get(target,key){
        if(key==="return"){
          assert.ok(!outer&&t.n===5,path);
          assert.equal(Reflect.get(target,key),undefined,path);
          t.close++;
          return undefined;
        }
        assert.equal(key,"next",path);
        const method=Reflect.get(target,key);
        return function(...values) {
          assert.equal(values.length,0,path);
          const i=t.n++,step=Reflect.apply(method,target,[]);
          assert.equal(step.done,outer&&i===6,path);
          assert.equal(step.value,self[i],path);
          if(outer) assert.equal(i,index,path);
          else assert.equal(step.value,cells[index][i],path);
          return step;
        };
      }});
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target){
      assert.equal(fmt,undefined,path);
      assert.equal(traces.length,index+2,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],tag(index),path);
      const audit=checkedDateOptions(ctx,path,args[1],opts());
      fmt=Reflect.construct(fn,[args[0],audit.proxy],target);
      audit.at(dateOptionKeys.length);
      resolved(fmt,cells[index][0],path);
      fresh(fmt);
      return fmt;
    }});
    hook(ctx,"Date",{construct(fn,args,target){
      assert.equal(target,ctx.Date,path);
      assert.ok(fmt&&!d,path);
      assert.deepEqual(Array.from(args),cells[index].slice(1,4),path);
      d=Reflect.construct(fn,args,target);
      assert.equal(d.getTime(),Date.UTC(...cells[index].slice(1,4)),path);
      fresh(d);
      return d;
    }});
    for(const k of [ctx.Symbol.toPrimitive,"valueOf"]) hook(ctx.Date.prototype,k,{apply(fn,self,args){
      assert.equal(self,d,path);
      const first=conversions++%2===0;
      assert.equal(k,first?ctx.Symbol.toPrimitive:"valueOf",path);
      assert.deepEqual(Array.from(args),first?["number"]:[],path);
      const ms=Reflect.apply(fn,self,args);
      assert.equal(ms,d.getTime(),path);
      return ms;
    }});
    hook(fp,"formatToParts",{apply(fn,self,args){
      assert.equal(self,fmt,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],d,path);
      assert.equal(xs,undefined,path);
      xs=Reflect.apply(fn,self,args);
      assert.equal(conversions,2,path);
      fresh(xs);
      shape(ctx,xs,partition(index),path);
      return xs;
    }});
    hook(ctx.Array.prototype,"find",{apply(fn,self,args){
      if(!xs||self!==xs) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      const cal=cells[index][0],month=finds++%2===0;
      const key=month?"month":cells[index][4];
      const expected=partition(index).findIndex(p=>p.type===key);
      let visited=0;
      const callback=new Proxy(args[0],{apply(test,that,a){
        const i=visited++;
        assert.equal(a.length,3,path);
        assert.equal(a[0],self[i],path);
        assert.equal(a[1],i,path);
        assert.equal(a[2],self,path);
        const passed=Reflect.apply(test,that,a);
        assert.equal(passed,i===expected,path);
        return passed;
      }});
      const result=Reflect.apply(fn,self,[callback]);
      scans+=visited;
      assert.equal(visited,expected+1,path);
      assert.equal(result,self[expected],path);
      assert.equal(queue.length,0,path);
      queue.push(["notSameValue",result,undefined,cal+" calendar date should have "+(month?"month":"year")+" part"]);
      if(month) queue.push(["sameValue","string","string",cal+" month part value should be a string"]);
      return result;
    }});
    const get=new Proxy(desc.get,{apply(fn,self,args){
      assert.equal(self,fmt,path);
      assert.equal(checks,index*4+3,path);
      assert.equal(args.length,0,path);
      const bound=Reflect.apply(fn,self,args);
      fresh(bound);
      probe=new Proxy(bound,{apply(call,that,a){
        assert.equal(that,fmt,path);
        assert.equal(a.length,1,path);
        assert.equal(a[0],d,path);
        formatted=Reflect.apply(call,that,a);
        assert.equal(conversions,4,path);
        assert.equal(formatted,partition(index).map(x=>x.value).join(""),path);
        return formatted;
      }});
      return probe;
    }});
    Object.defineProperty(fp,"format",{...desc,get});
    undo.unshift(()=>Object.defineProperty(fp,"format",desc));
    hook(ctx.Array.prototype,"map",{apply(fn,self,args){
      if(!xs||self!==xs) return Reflect.apply(fn,self,args);
      assert.equal(args.length,1,path);
      assert.equal(typeof formatted,"string",path);
      let n=0;
      const callback=new Proxy(args[0],{apply(f,that,a){
        const i=n++;
        assert.equal(a.length,3,path);
        assert.equal(a[0],xs[i],path);
        assert.equal(a[1],i,path);
        assert.equal(a[2],xs,path);
        const out=Reflect.apply(f,that,a);
        assert.equal(out,xs[i].value,path);
        return out;
      }});
      mapped=Reflect.apply(fn,self,[callback]);
      maps+=n;
      assert.equal(n,xs.length,path);
      fresh(mapped);
      assert.equal(Object.getPrototypeOf(mapped),ctx.Array.prototype,path);
      assert.equal(mapped.length,xs.length,path);
      for(let i=0;i<n;i++) assert.deepEqual(Object.getOwnPropertyDescriptor(mapped,i),data(xs[i].value),path);
      return mapped;
    }});
    hook(ctx.Array.prototype,"join",{apply(fn,self,args){
      if(!mapped||self!==mapped) return Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(args),[""],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,formatted,path);
      queue.push(["sameValue",formatted,result,"format() and formatToParts() should produce consistent results for "+cells[index][0]+" calendar"]);
      return result;
    }});
    for(const key of ["sameValue","notSameValue"]) hook(ctx.assert,key,{apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      const expected=queue.shift();
      assert.equal(expected?.[0],key,path);
      assert.equal(args.length,3,path);
      for(let i=0;i<3;i++) assert.equal(args[i],expected[i+1],path);
      const result=Reflect.apply(fn,self,args);
      if(++checks%4===0){
        index++;
        fmt=d=xs=formatted=probe=mapped=undefined;
        conversions=0;
      }
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:7000}),undefined,path);
    assert.deepEqual(traces,[{n:7,close:0},...cells.map(()=>({n:5,close:1}))],path);
    assert.deepEqual([index,queue.length,checks,finds,scans,maps],[6,0,24,12,40,42],path);
    return checks;
  }finally{for(const restore of undo) restore();}
}
