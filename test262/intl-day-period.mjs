import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkSignPieces} from "./intl-sign.mjs";

const paths=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/dayPeriod-long-en.js","c9a5afc70387c3439ca0e3804a3670a01da4140b3892e6ec82f08102a74a1842"],
  ["test/intl402/DateTimeFormat/prototype/format/dayPeriod-narrow-en.js","0760eee3f3997a39aa583b709de9870d9159fd3369e7d8bd54512ce8abdde1cd"],
  ["test/intl402/DateTimeFormat/prototype/format/dayPeriod-short-en.js","92ba1ef32042121fe6bfc78a1d31be373856081a1ccd17b328a08018cf2988f8"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/dayPeriod-long-en.js","715716900acf6e868d3e367defe8e8a19cf58db3f117c0a6ff610c0f3500462d"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/dayPeriod-narrow-en.js","e77267ff386e82fef9f2816b092bbfe86f8fae3238806c4ff5937966c4844f20"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/dayPeriod-short-en.js","fe08e26203324320096dc1dae0baf3f1acce0dd870e193bdf36de9aa25f2b514"]
]);

export const intlDayPeriodSite=path=>paths.has(path);
export const intlDayPeriodProfile=path=>paths.has(path)?"intlDayPeriod":undefined;
export function intlDayPeriodMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlDayPeriodProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DateTimeFormat-dayPeriod"],["compareArray.js"],
      ["assert.js","sta.js","compareArray.js"],["sloppy","strict"]],path);
}

const hour=h=>String(h%12||12);
const input=h=>[2017,11,12,h,0,0,0];
function output(label,h,numeric) {
  const current=["dayPeriod",label];
  return numeric?[["hour",hour(h)],["literal"," "],current]:[current];
}
function plan(ctx,path) {
  assert.ok(paths.has(path),path);
  const width=/dayPeriod-(long|narrow|short)-en\.js$/.exec(path)[1];
  const parts=path.includes("/formatToParts/");
  const expected=["in the morning",width==="narrow"?"n":"noon","in the afternoon","in the evening","at night"];
  const configs=[{dayPeriod:width},{dayPeriod:width,hour:"numeric"}];
  const fs=configs.map(options=>{
    const f=new ctx.Intl.DateTimeFormat("en",options),r=f.resolvedOptions();
    assert.ok(["UTC","Etc/UTC"].includes(r.timeZone),path);
    assert.equal(r.locale,"en",path);
    assert.equal(r.calendar,"gregory",path);
    assert.equal(r.numberingSystem,"latn",path);
    assert.equal(r.dayPeriod,width,path);
    if(options.hour) assert.equal(r.hourCycle,"h12",path);
    return f;
  });
  // Check both shapes for every hour, including the actual separator.
  // No fixed CLDR cutoff and no normalization of U+202F in this script.
  const labels=Array.from({length:24},(_,h)=>{
    const ms=Date.UTC(...input(h)),label=fs[0].format(ms);
    fs.forEach((f,n)=>{
      const ps=output(label,h,n);
      checkSignPieces(ctx,f.formatToParts(ms),ps,path);
      assert.equal(f.format(ms),ps.map(p=>p[1]).join(""),path);
    });
    return label;
  });
  let start=0;
  const runs=[];
  for(const label of labels) {
    if(runs.at(-1)!==label) runs.push(label);
  }
  if(runs[0]===expected.at(-1)) start=1;
  assert.deepEqual(runs.slice(start),expected,path);
  return {width,parts,expected,labels,configs};
}

export function preflightIntlDayPeriod(ctx,path) {
  plan(ctx,path);
}

function schedule(ctx,{parts,labels,expected}) {
  const steps=[];
  const same=(value,message)=>steps.push(["same",value,value,message]);
  for(let h=0;h<24;h++) steps.push(["date",h]);
  steps.push(["new",0]);
  labels.forEach((label,h)=>{
    steps.push(["format",0,h]);
    if(parts) {
      const msg="dayPeriod-only formatting for "+new ctx.Date(...input(h));
      same(1,"length should be 1, "+msg);
      same("dayPeriod","part type is dayPeriod. "+msg);
    }
  });
  for(const name of ["unexpected","unused"]) steps.push(["compare",name+" dayPeriods: "]);
  labels.forEach((label,h)=>{
    const prev=labels.at(h-1);
    steps.push(["at","observedDayPeriods",h-1,prev]);
    if(label===prev) return;
    steps.push(["at","expectedDayPeriods",expected.indexOf(label)-1,prev]);
    same(prev,label+" must be preceded by "+prev);
  });
  same(expected.length,"dayPeriods must be contiguous");
  steps.push(["new",1]);
  labels.forEach((label,h)=>{
    steps.push(["format",1,h]);
    const msg="numeric hour must precede dayPeriod";
    if(!parts) return same(hour(h)+" "+label,msg);
    same(3,"length should be 3, "+msg);
    same(hour(h),"hour part value. "+msg);
    same("hour","hour part type. "+msg);
    same(" ","literal part value. "+msg);
    same("literal","literal part type. "+msg);
    same(label,"expected part value. "+msg);
    same("dayPeriod","expected part type. "+msg);
  });
  return steps;
}

export function traceIntlDayPeriod(ctx,script,path) {
  const data=plan(ctx,path), {parts,expected,labels,configs}=data;
  const queue=schedule(ctx,data),undo=[],seen=new Set(),dates=[];
  const hook=(obj,key,traps)=>hookNumberUnit(undo,obj,key,traps,path);
  const proto=ctx.Intl.DateTimeFormat.prototype,fmt=Object.getOwnPropertyDescriptor(proto,"format");
  let pos=0,total=0,instance,index,bound,forward;
  function step(kind) {
    const [tag,...info]=queue[pos++]??[];
    assert.equal(tag,kind,`${path} step ${pos}`);
    return info;
  }
  function invoke(fn,self,args) {
    const [n,h]=step("format");
    assert.equal(n,index,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],dates[h],path);
    assert.equal(args[0],ctx.inputs[h],path);
    assert.equal(h,ctx.h,path);
    const out=Reflect.apply(fn,self,args), ps=output(labels[h],h,n);
    if(parts) {
      assert.equal(self,instance,path);
      checkSignPieces(ctx,out,ps,path,seen);
    } else assert.equal(out,ps.map(p=>p[1]).join(""),path);
    return out;
  }
  try {
    hook(ctx,"Date",{construct(fn,args,target) {
      const [h]=step("date");
      assert.deepEqual(Array.from(args),input(h),path);
      const d=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(d),fn.prototype,path);
      assert.equal(d.getTime(),Date.UTC(...input(h)),path);
      assert.ok(d.getTimezoneOffset()===0,path);
      assert.ok(!seen.has(d),path);
      seen.add(d);
      dates.push(d);
      return d;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      [index]=step("new");
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      const o=args[1], config=configs[index];
      assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(o),Object.keys(config),path);
      for(const k of Object.keys(config)) assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
        {value:config[k],enumerable:true,configurable:true,writable:true},path);
      if(index===0) {
        assert.deepEqual(Array.from(ctx.expectedDayPeriods),expected,path);
        hook(ctx,"arrayAt",{apply(f,t,x) {
          const [k,i,expectedValue]=step("at");
          assert.equal(x.length,2,path);
          assert.equal(x[0],ctx[k],path);
          assert.equal(x[1],i,path);
          const out=Reflect.apply(f,t,x);
          assert.equal(out,expectedValue,path);
          return out;
        }});
      }
      instance=Reflect.construct(fn,args,target);
      assert.ok(!seen.has(instance),path);
      seen.add(instance);
      bound=forward=undefined;
      return instance;
    }});
    hook(proto,"formatToParts",{apply(fn,self,args) {
      assert.ok(parts,path);
      return invoke(fn,self,args);
    }});
    Object.defineProperty(proto,"format",{...fmt,get:new Proxy(fmt.get,{apply(fn,self,args) {
      assert.ok(!parts,path);
      assert.equal(instance,self,path);
      assert.equal(args.length,0,path);
      const f=Reflect.apply(fn,self,args);
      if(!bound) {
        assert.ok(!seen.has(f),path);
        seen.add(f);
        bound=f;
        forward=new Proxy(f,{apply:invoke});
      }
      assert.equal(f,bound,path);
      return forward;
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",fmt));
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      const [msg]=step("compare");
      assert.deepEqual(Array.from(ctx.observedDayPeriods),labels,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],msg.startsWith("unused")?ctx.unusedDayPeriods:ctx.unexpectedDayPeriods,path);
      for(const a of [args[0],args[1]]) {
        assert.ok(Array.isArray(a)&&Object.getPrototypeOf(a)===ctx.Array.prototype,path);
        assert.equal(a.length,0,path);
      }
      assert.equal(args[2],msg,path);
      total++;
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.deepEqual(Array.from(args),step("same"),path);
      total++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(pos,queue.length,path);
    assert.equal(total,parts?224:32,path);
    return total;
  } finally {
    for(const restore of undo) restore();
  }
}
