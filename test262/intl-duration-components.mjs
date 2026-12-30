import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDurationBag} from "./intl-duration-reject.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/fractions-of-subsecond-units-en.js","85ad76dcedacf8ded4b2426146acfcda3be758ab1150dd01d68fefd384bf2a5e"],
  ["test/intl402/DurationFormat/prototype/format/mixed-non-numeric-styles-es.js","6f1797265203cc910a0f8ed16a961810b1f130c01e79b95ab6adee14d28ff8bc"],
  ["test/intl402/DurationFormat/prototype/format/mixed-short-and-numeric.js","fe1013554b097105adac5dd157460de675ec13a37767306933ace3f8382d2ada"],
  ["test/intl402/DurationFormat/prototype/format/rounding-mode-trunc-for-seconds.js","ccbff7fed790ee3555f665aaf2b80255c0537e6673d82db0926a5babc1ff3d59"]
]);
export const intlDurationComponentsSite=path=>files.has(path);
export function intlDurationComponentsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationComponents",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const allGets=["localeMatcher","numberingSystem","style",
  ...units.flatMap(k=>[k,k+"Display"]),"fractionalDigits"];

const data=v=>({value:v,writable:true,enumerable:true,configurable:true});
const bases=["long","short","narrow"];
const truncMessage='Intl.DurationFormat should format seconds, milliseconds and microseconds with `roundingMode: "trunc"`';

function schedule(path) {
  assert.ok(files.has(path),path);
  const unit=(unit,n,unitDisplay="short",extra={},convert=[])=>({
    n,options:{style:"unit",unit,unitDisplay,...extra},convert
  });
  if(path.endsWith("/mixed-short-and-numeric.js")) {
    return {locale:"en",clock:true,records:[{
      options:{minutes:"numeric",seconds:"numeric"},
      input:{days:5,hours:1,minutes:2,seconds:3},
      calls:[unit("day",5),unit("hour",1),{n:2},{n:3,options:{minimumIntegerDigits:2}}],
      style:"short",size:3
    }]};
  }
  if(path.endsWith("/fractions-of-subsecond-units-en.js")) {
    const input={seconds:3,milliseconds:444,microseconds:55,nanoseconds:6};
    const precision={minimumFractionDigits:0,maximumFractionDigits:9,roundingMode:"trunc"};
    return {locale:"en",split:true,records:["microseconds","nanoseconds"].map((key,i)=>({
      input,options:{[key]:"numeric"},style:"short",size:2+i,
      message:'DurationFormat output when '+key+' first "numeric" unit',
      calls:i===0?[unit("second",3),unit("millisecond","444.055006","short",precision,[444,55,6])]:
        [unit("second",3),unit("millisecond",444),unit("microsecond","55.006","short",precision,[55,6])]
    }))};
  }
  if(path.endsWith("/mixed-non-numeric-styles-es.js")) {
    const input=Object.fromEntries(units.map((k,i)=>[k,[1,2,3,0,4,5,6,7,8,9][i]]));
    const maps=[[2,2,2,1,1,1,0,0,0,2],[0,1,2,0,1,2,0,1,2,0]];
    return {locale:"es",records:maps.flatMap(idx=>{
      const options=Object.fromEntries(units.map((k,i)=>[k,bases[idx[i]]]));
      const table=units.map(k=>unit(k.slice(0,-1),input[k],options[k]));
      return bases.map((style,i)=>({
        input,options:{...options,style},style,size:10,reuse:i>0,calls:i===0?table:[]
      }));
    })};
  }
  assert.ok(path.endsWith("/rounding-mode-trunc-for-seconds.js"),path);
  const table=[[0,1.5,{seconds:1,milliseconds:500}],[3,0.0015,{milliseconds:1,microseconds:500}],
    [6,0.0000015,{microseconds:1,nanoseconds:500}]];
  return {locale:"en",numeric:true,records:table.map(([width,n,input])=>({
    input,options:{seconds:"numeric",fractionalDigits:width},
    calls:[{n,options:{maximumFractionDigits:width,roundingMode:"trunc"}}],
    message:truncMessage
  }))};
}

export const intlDurationComponentsCount=path=>schedule(path).records.length;

function configuration(api,instance,locale,options,path) {
  const r=instance.resolvedOptions();
  assert.equal(r.locale,locale,path);
  if(api!=="ListFormat") assert.equal(r.numberingSystem,"latn",path);
  if(api==="DurationFormat") {
    assert.equal(r.style,options.style??"short",path);
    assert.equal(r.fractionalDigits,options.fractionalDigits,path);
    if(options.minutes==="numeric") assert.equal(r.seconds,"2-digit",path);
    for(const [k,v] of Object.entries(options))
      if(!(k==="seconds"&&options.minutes==="numeric")) assert.equal(r[k],v,path+" "+k);
  } else for(const [k,v] of Object.entries(options??{})) assert.equal(r[k],v,path+" "+k);
}

function ordered(lf,values,path) {
  const parts=Array.from(lf.formatToParts(values));
  assert.deepEqual(parts.filter(p=>p.type==="element").map(p=>p.value),values,path);
  return parts.map(p=>p.value).join("");
}

// Data gates are explicit. For actual list calls, also inspect the realized
// element order on the exact component strings, not just on placeholders.
export function preflightIntlDurationComponents(ctx,path) {
  const {locale,records,clock,numeric}=schedule(path);
  const {DurationFormat:DF,NumberFormat:NF,ListFormat:LF}=ctx.Intl;
  const digital=new DF(locale,{style:"digital"});
  configuration("DurationFormat",digital,locale,{style:"digital"},path);
  assert.equal(digital.resolvedOptions().hours,"numeric",path);
  if(clock||numeric) {
    const literals=Array.from(digital.formatToParts({hours:1,minutes:2,seconds:3}));
    assert.deepEqual(literals.filter(x=>x.type==="literal").map(x=>x.value),[":",":"],path);
  }
  assert.equal(new NF(locale).format(123),"123",path);
  assert.ok(!Array.from(new NF(locale).formatToParts(999)).some(p=>p.type==="group"),path);
  if(numeric) assert.deepEqual(records.map(r=>ctx.Number.prototype.toString.call(r.calls[0].n)),
    ["1.5","0.0015","0.0000015"],path);
  for(const rec of records) {
    const df=new DF(locale,rec.options);
    configuration("DurationFormat",df,locale,rec.options,path);
    const pieces=Array.from(df.formatToParts(rec.input));
    assert.ok(!pieces.some(x=>x.type==="group"||x.type==="minusSign"),path);
    if(clock) assert.ok(pieces.some(x=>x.type==="literal"&&x.value===":"),path);
    for(const call of rec.calls) {
      const nf=new NF(locale,call.options);
      configuration("NumberFormat",nf,locale,call.options,path);
      assert.ok(!Array.from(nf.formatToParts(call.n)).some(x=>x.type==="group"||x.type==="minusSign"),path);
    }
    if(!rec.style) continue;
    const opt={type:"unit",style:rec.style}, lf=new LF(locale,opt);
    configuration("ListFormat",lf,locale,opt,path);
    ordered(lf,Array.from({length:rec.size},(_,i)=>"item"+i),path);
  }
  return true;
}

// The untouched Script runs elsewhere. This second realm must exercise
// each constructor, component, list, assignment, accessor and assertion.
export function traceIntlDurationComponents(ctx,script,path) {
  const {locale,records,clock,split,numeric}=schedule(path);
  const {DurationFormat:DF,NumberFormat:NF,ListFormat:LF}=ctx.Intl;
  const todo=[],undo=[],seen=new Set(),inputs=new Map();
  const hook=(object,key,traps)=>hookNumberUnit(undo,object,key,traps,path);
  for(const r of records) {
    const add=(kind,c)=>todo.push({kind,r,c});
    if(numeric) add("DurationFormat");
    for(const [i,c] of r.calls.entries()) {
      add("NumberFormat",c);
      add("getNF",c);
      for(const [j,n] of (c.convert??[]).entries()) {
        add("toString",n);
        if(j) add("padStart",String(n));
      }
      add("number",c);
      if(!numeric&&!(clock&&i===2)) add("push");
    }
    if(!numeric) {
      add("ListFormat");
      add("list");
      add("DurationFormat");
    }
    add("duration");
    add("assert");
  }
  let index=0,checks=0,nf,lf,df,list,options,values=[],expected,actual;
  const take=kind=>{
    const current=todo[index++];
    assert.equal(current?.kind,kind,path+" event "+index);
    return current;
  };
  function fresh(x,prototype) {
    assert.equal(Object.getPrototypeOf(x),prototype,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  function fields(x,config) {
    assert.deepEqual(Reflect.ownKeys(x),Object.keys(config),path);
    for(const [k,v] of Object.entries(config))
      assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),data(v),path);
  }
  function construct(api) {
    hook(ctx.Intl,api,{construct(fn,args,target) {
      const {r,c}=take(api);
      assert.equal(target,ctx.Intl[api],path);
      const config=api==="DurationFormat"?r.options:api==="NumberFormat"?c.options:
        {type:"unit",style:r.style};
      assert.equal(args.length,config?2:1,path);
      assert.equal(args[0],locale,path);
      if(config) {
        if(api==="DurationFormat"&&r.reuse) assert.equal(args[1],options,path);
        else fresh(args[1],ctx.Object.prototype);
        fields(args[1],config);
      }
      const gets=[];
      if(api==="DurationFormat") {
        options=args[1];
        args[1]=new Proxy(options,{get(o,k,receiver){
          gets.push(k);
          return Reflect.get(o,k,receiver);
        }});
      }
      const obj=Reflect.construct(fn,args,target);
      fresh(obj,fn.prototype);
      configuration(api,obj,locale,config,path);
      if(api==="DurationFormat") {
        assert.deepEqual(gets,allGets,path);
        df=obj;
      } else if(api==="NumberFormat") nf=obj;
      else lf=obj;
      return obj;
    }});
  }
  try {
    for(const api of ["DurationFormat","NumberFormat","ListFormat"]) construct(api);
    const d=Object.getOwnPropertyDescriptor(NF.prototype,"format");
    assert.equal(typeof d?.get,"function",path);
    Object.defineProperty(NF.prototype,"format",{...d,get:new Proxy(d.get,{
      apply(fn,self,args) {
        const {c}=take("getNF");
        assert.equal(self,nf,path);
        assert.equal(args.length,0,path);
        const format=Reflect.apply(fn,self,args);
        return new Proxy(format,{apply(call,receiver,items) {
          assert.equal(take("number").c,c,path);
          assert.equal(receiver,nf,path);
          assert.deepEqual(Array.from(items),[c.n],path);
          const out=Reflect.apply(call,receiver,items);
          assert.equal(typeof out,"string",path);
          if(numeric) expected=out;
          else values.push(out);
          return out;
        }});
      }
    })});
    undo.unshift(()=>Object.defineProperty(NF.prototype,"format",d));
    if(split) {
      hook(ctx.Number.prototype,"toString",{apply(fn,self,args){
        assert.equal(self,take("toString").c,path);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,String(self),path);
        return out;
      }});
      hook(ctx.String.prototype,"padStart",{apply(fn,self,args){
        assert.equal(self,take("padStart").c,path);
        assert.deepEqual(Array.from(args),[3,"0"],path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,self.padStart(3,"0"),path);
        return out;
      }});
    }
    if(!numeric) {
      hook(ctx.Array.prototype,"push",{apply(fn,self,args) {
        take("push");
        if(self.length===0) {
          fresh(self,ctx.Array.prototype);
          list=self;
        }
        assert.equal(self,list,path);
        assert.deepEqual(Array.from(self),values.slice(0,self.length),path);
        const next=clock&&self.length===2?values[2]+":"+values[3]:values[self.length];
        assert.deepEqual(Array.from(args),[next],path);
        return Reflect.apply(fn,self,args);
      }});
      hook(LF.prototype,"format",{apply(fn,self,args) {
        const {r}=take("list");
        assert.equal(self,lf,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],list,path);
        const items=clock?[values[0],values[1],values[2]+":"+values[3]]:values;
        assert.equal(items.length,r.size,path);
        assert.deepEqual(Array.from(list),items,path);
        assert.deepEqual(Reflect.ownKeys(list),items.map((_,i)=>String(i)).concat("length"),path);
        for(const [i,v] of items.entries())
          assert.deepEqual(Object.getOwnPropertyDescriptor(list,String(i)),data(v),path);
        expected=Reflect.apply(fn,self,args);
        assert.equal(expected,ordered(self,items,path),path);
        return expected;
      }});
    }
    hook(DF.prototype,"format",{apply(fn,self,args) {
      const {r}=take("duration");
      assert.equal(self,df,path);
      assert.equal(args.length,1,path);
      if(inputs.has(r.input)) assert.equal(args[0],inputs.get(r.input),path);
      else {
        fresh(args[0],ctx.Object.prototype);
        inputs.set(r.input,args[0]);
      }
      const observed=watchDurationBag(ctx,path,args[0],r.input);
      actual=Reflect.apply(fn,self,[observed.proxy]);
      observed.readThrough();
      assert.equal(typeof actual,"string",path);
      assert.equal(actual,expected,path);
      return actual;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const {r}=take("assert");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),r.message?[actual,expected,r.message]:[actual,expected],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      if(!records[++checks]?.reuse) {
        values=[];
        list=undefined;
      }
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(index,todo.length,path);
    assert.equal(checks,records.length,path);
    return checks;
  } finally {
    for(const restore of undo) restore();
  }
}
