import assert from "node:assert/strict";
import {Script} from "node:vm";
import {watchDurationBag} from "./intl-duration-reject.mjs";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/negative-duration-style-default-en.js","6466509276997692c2e3a079514fb2503d779ee9143ab4fc22438b11e23aff2a"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-style-short-en.js","fae17763f4fb50962fef0e6eed7358ccfcf33b475db19c22881ed2dcbd3ea369"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-with-leading-zero-style-default-en.js","f53821147f3db70adf53c28eb08bb8bf2fb5b34ed4dd1c9a7de35d4bc938232b"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-with-leading-zero-style-digital-en.js","416c8de2611b50ba4660d4460a143bc9259567da80f968c50fc6459e15260c98"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-with-leading-zero-style-long-en.js","6d990534ea24d22bb8e6e414e5575670c4e97455b145c04291f97b5ddfbd2f66"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-with-leading-zero-style-narrow-en.js","022d57ae3ceedbe700876dd137f526738f5dd02e7517c55e4edd4b92e75d162b"],
  ["test/intl402/DurationFormat/prototype/format/negative-duration-with-leading-zero-style-short-en.js","b7a6acddd5b459ae56e47d8a49ccf5613a92e1c3994acc2c8a5adcee04135b52"],
  ["test/intl402/DurationFormat/prototype/format/negative-durationstyle-digital-en.js","953cd7c0386eef23eafc507371ff716a0fe1fba7cb6ed396331b2d727e5bc636"],
  ["test/intl402/DurationFormat/prototype/format/negative-durationstyle-long-en.js","9624be74fc4532e09bb819f0da3dca6ffe03c12ca60ae07241cd6062d54f5ce2"],
  ["test/intl402/DurationFormat/prototype/format/negative-durationstyle-narrow-en.js","3a5f275152ec1dc9eee8b8aa1b0b376f1e09e211377ae9340154750ca748edd7"],
  ["test/intl402/DurationFormat/prototype/format/style-default-en.js","13e060f12d0804ddf15f583f88cfe084b89c3ff9852445972bc0e78d19c48c86"],
  ["test/intl402/DurationFormat/prototype/format/style-digital-en.js","3fd938a1d1dac0396c0dc8dee7c0559db5e154ee5ecb45280e61d6a9b1c3a0ba"],
  ["test/intl402/DurationFormat/prototype/format/style-long-en.js","51182355aca5bfcddac2ca0eb41f7912a1691cd3fb2028d3c937d816299886a8"],
  ["test/intl402/DurationFormat/prototype/format/style-narrow-en.js","c9ce1ba90f553c13e6e835b9e4d97118a745dd1df29ff47d8062d0ab9450f871"],
  ["test/intl402/DurationFormat/prototype/format/style-short-en.js","2f7995788bc3a3ede4d03338e5ae6adcff801e567a01b8d44ff0cdecca512819"]
]);
export const intlDurationPatternSite=path=>files.has(path);
export function intlDurationPatternMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationPattern",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const numeric=style=>style==="numeric"||style==="2-digit";
const allGets=["localeMatcher","numberingSystem","style",
  ...units.flatMap(k=>[k,k+"Display"]),"fractionalDigits"];
const data=value=>({value,writable:true,enumerable:true,configurable:true});

export function durationPatternPlan(path,parts) {
  const [,label]=/style-(default|long|short|narrow|digital)-en\.js$/.exec(path);
  const options=label==="default"?{}:{style:label};
  const leading=path.includes("leading-zero");
  if(leading) options.hoursDisplay="always";
  const negative=path.includes("/negative-");
  const positive=[1,2,3,3,4,5,6,7,8,9];
  const entries=parts?(negative?[1,2,3,4,5,6,7,123,456,789]:[7,8,9,123,456,789]):positive;
  const duration=leading?{hours:0,seconds:-1}:
    Object.fromEntries(units.slice(-entries.length).map((k,i)=>[k,negative?-entries[i]:entries[i]]));
  return {label,options,duration,negative};
}

// Observe only the selected sub-operations. No assumption pins a final
// duration string or any individual localized number or list literal.
export function durationPatternGate(ctx,path,options,duration) {
  const df=new ctx.Intl.DurationFormat("en",options);
  const resolved=df.resolvedOptions();
  assert.equal(resolved.locale,"en",path);
  assert.equal(new ctx.Intl.NumberFormat("en",{numberingSystem:resolved.numberingSystem})
    .resolvedOptions().numberingSystem,resolved.numberingSystem,path);
  if(numeric(resolved.hours)) {
    const probe=df.formatToParts({hours:1,minutes:2,seconds:3});
    assert.deepEqual(Array.from(probe,p=>p.type==="literal"?p.value:null)
      .filter(x=>x!==null),[":",":"],path);
  }
  if(resolved.milliseconds==="numeric" &&
    units.slice(7).some(k=>duration[k]))
    assert.equal(new Script("10 ** 9").runInContext(ctx,{timeout:500}),1000000000,path);
  return resolved;
}

export function preflightIntlDurationPattern(ctx,path) {
  assert.ok(files.has(path),path);
  const {options,duration}=durationPatternPlan(path,false);
  checkDurationPattern(ctx,path,options,duration);
  return true;
}

export function checkDurationPattern(ctx,path,options,duration) {
  const r=durationPatternGate(ctx,path,options,duration);
  const style=options.style??"short", digital=style==="digital";
  const forced=r.hours==="2-digit";
  assert.equal(r.style,style,path);
  assert.deepEqual(Object.keys(r),["locale","numberingSystem","style",
    ...units.flatMap(k=>[k,k+"Display"])],path);
  for(const [i,k] of units.entries()) {
    const timed=digital||forced;
    const field=i<4?(digital?"short":style):!timed?style:
      i===4?(forced?"2-digit":"numeric"):i<7?"2-digit":"numeric";
    const visible=i===4?digital||options.hoursDisplay==="always":i>=5&&i<7&&timed;
    assert.equal(r[k],field,path+" "+k);
    assert.equal(r[k+"Display"],visible?"always":"auto",path+" "+k+"Display");
  }
  return r;
}

function decimal(d) {
  if(!units.slice(7).some(k=>d[k])) return d.seconds??0;
  const n=[d.seconds,d.milliseconds,d.microseconds,d.nanoseconds].reduce(
    (n,v)=>1000n*n+BigInt(v??0),0n);
  const whole=n/1000000000n;
  const digits=String((n<0n?-n:n)%1000000000n).padStart(9,"0").replace(/0+$/,"");
  return digits?String(whole)+"."+digits:String(whole);
}

function events(r,d) {
  const rows=[];
  let continuation=false;
  for(const unit of units) {
    const style=r[unit], time=numeric(style);
    const tail=unit==="seconds"&&r.milliseconds==="numeric";
    let input=tail?decimal(d):d[unit]??0;
    const visible=unit==="minutes"&&continuation&&
      (r.secondsDisplay==="always"||units.slice(6).some(k=>d[k]));
    if(input!==0||r[unit+"Display"]==="always"||visible) {
      const options={numberingSystem:r.numberingSystem};
      if(tail) Object.assign(options,{
        maximumFractionDigits:r.fractionalDigits??9,
        minimumFractionDigits:r.fractionalDigits??0,roundingMode:"trunc"
      });
      if(rows.length) options.signDisplay="never";
      else if(input===0&&Object.values(d).some(x=>x<0)) input=-0;
      if(style==="2-digit") options.minimumIntegerDigits=2;
      const singular=unit.slice(0,-1);
      if(time) options.useGrouping=false;
      else Object.assign(options,{style:"unit",unit:singular,unitDisplay:style});
      rows.push({unit:singular,input,options,continuation});
      if(time) continuation=true;
    }
    if(tail) break;
  }
  return rows;
}

function object(ctx,x,expected,path,proto=ctx.Object.prototype) {
  assert.equal(Object.getPrototypeOf(x),proto,path);
  assert.deepEqual(Reflect.ownKeys(x).sort(),Object.keys(expected).sort(),path);
  for(const [k,v] of Object.entries(expected))
    assert.deepEqual(Object.getOwnPropertyDescriptor(x,k),data(v),path);
}

// The monitor runs in the second realm only. Keep the harness source intact.
// Recover the helper's grouped records directly from the nested calls and
// compare every argument even when two rendered numbers happen to coincide.
export function traceDurationPattern(ctx,script,path,parts,compare) {
  const p=durationPatternPlan(path,parts);
  const resolved=checkDurationPattern(ctx,path,p.options,p.duration);
  return traceDurationCases(ctx,script,path,[{...p,resolved}],parts,compare);
}

// Each record specifies one complete assertion group. The default is to
// construct a fresh DurationFormat. A reuse must target the current instance.
export function traceDurationCases(ctx,script,path,sequence,parts=false,compare=undefined) {
  assert.ok(sequence.length>0 && !sequence[0].reuse,path);
  const DF=ctx.Intl.DurationFormat,NF=ctx.Intl.NumberFormat,LF=ctx.Intl.ListFormat;
  const undo=[], groups=[], seen=new Set();
  const hook=(obj,k,traps)=>hookNumberUnit(undo,obj,k,traps,path);
  let df,duration,nf,lf,expected,actual,flattened,strings,checks;
  const argumentsByModel=new Map();
  const observeArgument=(item,model)=>{
    object(ctx,item,model,path);
    if(argumentsByModel.has(model)) assert.equal(item,argumentsByModel.get(model),path);
    else {
      assert.ok(!seen.has(item),path);
      seen.add(item);
      argumentsByModel.set(model,item);
    }
  };
  let p,resolved,rows,cursor,done,phase,round=0,count=0;
  const start=()=>{
    p=sequence[round];resolved=p.resolved;
    groups.length=0;
    rows=p.empty?[]:events(resolved,p.helper??p.duration);
    cursor=0;done=0;
    expected=p.empty?"":undefined;
    phase=p.reuse?(p.empty?"actual":"helper"):"construct";
  };
  start();
  const afterNumber=()=>cursor<rows.length?"number":"list";
  const fresh=(v,proto)=>{
    assert.equal(Object.getPrototypeOf(v),proto,path);
    assert.ok(!seen.has(v),path);
    seen.add(v);
  };
  try {
    hook(ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"construct",path);
        assert.equal(target,ctx.Intl.DurationFormat,path);
        assert.equal(args[0],"en",path);
        const reads=[];
        if(Object.keys(p.options).length) {
          assert.equal(args.length,2,path);
          object(ctx,args[1],p.options,path);
          args=[args[0],new Proxy(args[1],{
            get(o,k,r) { reads.push(k); return Reflect.get(o,k,r); }
          })];
        } else assert.equal(args.length,1,path);
        df=Reflect.construct(fn,args,target);
        fresh(df,DF.prototype);
        if(args.length===2) assert.deepEqual(reads,allGets,path);
        phase=p.empty?"actual":"helper";
        return df;
      }
    });
    hook(ctx,parts?"partitionDurationFormatPattern":"formatDurationFormatPattern",{
      apply(fn,self,args) {
        assert.equal(phase,"helper",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],df,path);
        duration=args[1];
        observeArgument(duration,p.helper??p.duration);
        phase="resolve";
        expected=Reflect.apply(fn,self,args);
        assert.equal(phase,"flatten",path);
        if(parts) compare.expected(ctx,expected,flattened,path);
        else assert.equal(expected,flattened.map(x=>x.value).join(""),path);
        phase="actual";
        return expected;
      }
    });
    hook(DF.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(phase,"resolve",path);
        assert.equal(self,df,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.deepEqual(result,resolved,path);
        phase=afterNumber();
        return result;
      }
    });
    hook(ctx.Intl,"NumberFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"number",path);
        assert.equal(target,ctx.Intl.NumberFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"en",path);
        object(ctx,args[1],rows[cursor].options,path,null);
        nf=Reflect.construct(fn,args,target);
        fresh(nf,NF.prototype);
        phase="parts";
        return nf;
      }
    });
    hook(NF.prototype,"formatToParts",{
      apply(fn,self,args) {
        assert.equal(phase,"parts",path);
        assert.equal(self,nf,path);
        const row=rows[cursor];
        assert.deepEqual(Array.from(args),[row.input],path);
        const output=Reflect.apply(fn,self,args);
        fresh(output,ctx.Array.prototype);
        assert.ok(output.length>0,path);
        if(parts) assert.ok(output.length<=65536,path);
        if(row.continuation) groups.at(-1).push({type:"literal",value:":"});
        else groups.push([]);
        for(const {type,value} of output) {
          assert.equal(typeof type,"string",path);
          assert.equal(typeof value,"string",path);
          groups.at(-1).push({type,value,unit:row.unit});
        }
        cursor++;
        phase=afterNumber();
        return output;
      }
    });
    hook(ctx.Intl,"ListFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"list",path);
        assert.equal(target,ctx.Intl.ListFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"en",path);
        object(ctx,args[1],{type:"unit",style:resolved.style==="digital"?"short":resolved.style},path);
        lf=Reflect.construct(fn,args,target);
        fresh(lf,LF.prototype);
        phase="combine";
        return lf;
      }
    });
    hook(LF.prototype,"formatToParts",{
      apply(fn,self,args) {
        assert.equal(phase,"combine",path);
        assert.equal(self,lf,path);
        assert.equal(args.length,1,path);
        strings=args[0];
        fresh(strings,ctx.Array.prototype);
        assert.deepEqual(Array.from(strings),groups.map(g=>g.map(a=>a.value).join("")),path);
        const items=Reflect.apply(fn,self,args);
        fresh(items,ctx.Array.prototype);
        flattened=[];
        let i=0;
        for(const {type,value} of items) {
          if(type==="element") {
            assert.ok(i<groups.length,path);
            flattened.push(...groups[i++]);
          } else {
            assert.equal(type,"literal",path);
            flattened.push({type,value});
          }
        }
        assert.equal(i,groups.length,path);
        phase="flatten";
        return items;
      }
    });
    hook(DF.prototype,parts?"formatToParts":"format",{
      apply(fn,self,args) {
        assert.equal(phase,"actual",path);
        assert.equal(self,df,path);
        assert.equal(args.length,1,path);
        observeArgument(args[0],p.duration);
        const watched=watchDurationBag(ctx,path,args[0],p.duration);
        actual=Reflect.apply(fn,self,[watched.proxy]);
        watched.readThrough();
        if(parts) checks=compare.actual(ctx,actual,expected,flattened,p,path);
        else {
          assert.equal(typeof actual,"string",path);
          const msg=p.message??((p.negative?"":"Assert ")+"DurationFormat format output using "+p.label+" style option");
          checks=[[expected,expected,msg]];
          assert.equal(actual,expected,path);
        }
        phase=p.json?"stringify":"assert";
        return actual;
      }
    });
    if(sequence.some(q=>q.json)) hook(ctx.JSON,"stringify",{
      apply(fn,self,args) {
        assert.equal(phase,"stringify",path);
        assert.equal(self,ctx.JSON,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],argumentsByModel.get(p.duration),path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,JSON.stringify(p.duration),path);
        phase="assert";
        return result;
      }
    });
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(self,ctx.assert,path);
        assert.deepEqual(Array.from(args),checks[done],path);
        const result=Reflect.apply(fn,self,args);
        ++count;
        if(++done===checks.length) {
          assert.equal(cursor,rows.length,path);
          if(++round<sequence.length) start();
          else phase="done";
        }
        return result;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(round,sequence.length,path);
    assert.equal(done,checks.length,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}

export function traceIntlDurationPattern(ctx,script,path) {
  assert.ok(files.has(path),path);
  return traceDurationPattern(ctx,script,path,false);
}
