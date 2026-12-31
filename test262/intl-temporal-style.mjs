import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const cases=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaindate-formatting-datetime-style.js","150529449dc2ecb5126c265bb0f5bddef41e4289d635f44595372e599ad3242e"],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaindatetime-formatting-datetime-style.js","3909a075078c525e24139d39b5bfca439d5dc7786555d72489e032bbdc6819b5"],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plainmonthday-formatting-datetime-style.js","d2adf6e87e0ca6f6cf930bc5fc6a46362d5b5be98f2e0bf174b422ccf6c5da18"],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaintime-formatting-datetime-style.js","6d6d1b93314dc1bce8529d13c95793dd31f1587480a91749f35a0d5e0d64cc99"],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plainyearmonth-formatting-datetime-style.js","cef222f6322ea9bf52709e873ff83bcd5a6cfa39b761ce14ec7bea7791d99147"]
]);

export const intlTemporalStyleSite=path=>cases.has(path);
export function intlTemporalStyleMetadata(row,profile) {
  const {path}=row;
  assert.ok(cases.has(path),path);
  assert.equal(row.sha256,cases.get(path),path);
  assert.equal(profile,"intlTemporalStyle",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const styles=["full","long","medium","short"];
const inputs={
  date:["PlainDate",2021,8,4],
  datetime:["PlainDateTime",2222,3,4,5,6,7,888,999,111],
  monthday:["PlainMonthDay",3,4,"gregory",5678],
  time:["PlainTime",0,34,56,777,888,999],
  yearmonth:["PlainYearMonth",2222,1,"gregory",30]
};
const dateTable={
  date:["Wednesday, August 4, 2021","August 4, 2021","Aug 4, 2021","8/4/21"],
  datetime:["Monday, March 4, 2222","March 4, 2222","Mar 4, 2222","3/4/22"],
  monthday:["March 4","March 4","Mar 4","3/4"],
  yearmonth:["January 2222","January 2222","Jan 2222","1/22"]
};
function text(type,d,t) {
  if(!d&&type!=="time"&&type!=="datetime"||!t&&type==="time") return undefined;
  const k=styles.indexOf(d),a=d?dateTable[type]?.[k]:undefined;
  const b=type==="time"?(t==="short"?"12:34 AM":"12:34:56 AM"):
    t&&type==="datetime"?(t==="short"?"5:06 AM":"5:06:07 AM"):undefined;
  return a&&b?a+(k<2?" at ":", ")+b:a??b;
}

function expected(type,dateStyle,timeStyle) {
  const dateFields=["year","month","day"];
  const timeFields=["hour","minute","second","millisecond","microsecond","nanosecond"];
  const values=type==="time"?["12","34","56","777","888","999"]:["5","6","7","888","999","111"];
  const all=[];
  function query(key,style,field,needle,flag) {
    const message=key+"Style="+style+": "+field+(flag?" should":" should not")+" appear";
    all.push([needle,flag,message]);
  }
  if(dateStyle) {
    const [,a,b,c,d]=inputs[type];
    let year,month,day;
    if(type==="monthday") [year,month,day]=[d,a,b];
    else if(type==="yearmonth") [year,month,day]=[a,b,d];
    else [year,month,day]=[a,b,c];
    const compact=dateStyle==="short";
    query("date",dateStyle,"year",String(compact?year%100:year),type!=="monthday");
    query("date",dateStyle,"month",String(month),compact);
    query("date",dateStyle,"day",String(day),type!=="yearmonth");
    if(type==="datetime"&&dateStyle==="full") query("date",dateStyle,"day of week","Monday",true);
    if(type==="datetime"&&!timeStyle) {
      for(let i=0;i<timeFields.length;i++) query("date",dateStyle,timeFields[i],values[i],false);
    }
  }
  if(timeStyle) {
    if(type==="datetime"&&!dateStyle) {
      for(let i=0;i<3;i++) query("time",timeStyle,dateFields[i],String(i+2),false);
    }
    for(let i=0;i<timeFields.length;i++)
      query("time",timeStyle,timeFields[i],values[i],i<2||i===2&&timeStyle!=="short");
  }
  return all;
}

function plan(type) {
  const list=[];
  function push(dateStyle,timeStyle) {
    const options={...(dateStyle?{dateStyle}:{}),...(timeStyle?{timeStyle}:{}),timeZone:"Pacific/Apia"};
    const output=text(type,dateStyle,timeStyle);
    const item={options,output};
    if(output===undefined) item.thrown=dateStyle?"dateStyle="+dateStyle:"timeStyle="+timeStyle;
    else if(type!=="datetime"&&dateStyle&&timeStyle) {
      item.reference=type==="time"?timeStyle:dateStyle;
      item.message="dateStyle = "+dateStyle+", timeStyle = "+timeStyle;
    } else item.hints=expected(type,dateStyle,timeStyle);
    list.push(item);
  }
  if(type==="datetime") {
    for(const d of styles) push(d);
    for(const t of styles) push(undefined,t);
    for(const d of styles) for(const t of styles) push(d,t);
  } else if(type==="time") {
    for(const d of styles) push(d);
    for(const t of styles) {
      push(undefined,t);
      for(const d of styles) push(d,t);
    }
  } else {
    for(const t of styles) push(undefined,t);
    for(const d of styles) {
      push(d);
      for(const t of styles) push(d,t);
    }
  }
  return list;
}

// An untouched realm is exercised separately by the Temporal adapter.
// Per Script check one input, all 24 formatter lifetimes, field search
// order, the exact assertion strings and any TypeError provenance.
export function observeIntlTemporalStyle(row,script,ctx) {
  const {path}=row,type=/temporal-plain([a-z]+)-formatting-datetime-style\.js$/.exec(path)?.[1];
  intlTemporalStyleMetadata(row,"intlTemporalStyle");
  const [name,...values]=inputs[type],calls=plan(type),undo=[];
  const DF=ctx.Intl.DateTimeFormat,seen=new Set(),errors=new Set(),methods=new Set(),prior=new Map();
  const hook=(obj,key,handlers)=>hookNumberUnit(undo,obj,key,handlers,path);
  let input,instance,item,active,answer,thunk,count=0,nth=0,finished=0,checked=0,compared=0;
  function step(was,now) {
    assert.equal(active,was,path);
    active=now;
  }
  function done() {active="idle";finished++;}
  try {
    hook(ctx.Temporal,name,{construct(fn,args,target) {
      step(undefined,"idle");
      assert.equal(target,ctx.Temporal[name],path);
      assert.deepEqual(Array.from(args),values,path);
      input=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(input),fn.prototype,path);
      if(type!=="time") assert.equal(input.calendarId,values.includes("gregory")?"gregory":"iso8601",path);
      return input;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("idle","build");
      assert.equal(count,finished,path);
      item=calls[count++];
      assert.ok(item,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(item.options),path);
      assert.deepEqual({...args[1]},item.options,path);
      instance=Reflect.construct(fn,args,target);
      assert.ok(!seen.has(instance),path);
      seen.add(instance);
      const r=instance.resolvedOptions();
      assert.deepEqual([r.locale,r.calendar,r.numberingSystem,r.timeZone,r.dateStyle,r.timeStyle],
        ["en-US","gregory","latn",item.options.timeZone,item.options.dateStyle,item.options.timeStyle],path);
      if(item.options.timeStyle) assert.equal(r.hourCycle,"h12",path);
      nth=0;
      step("build",item.thrown?"throws":"getter");
      return instance;
    }});
    const d=Object.getOwnPropertyDescriptor(DF.prototype,"format");
    Object.defineProperty(DF.prototype,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
      step("getter","invoke");
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      const original=Reflect.apply(fn,self,args);
      assert.ok(!methods.has(original),path);
      methods.add(original);
      return new Proxy(original,{apply(f,receiver,argv) {
        step("invoke","format");
        assert.equal(receiver,instance,path);
        assert.equal(argv.length,1,path);
        assert.equal(argv[0],input,path);
        if(item.thrown) {
          assert.ok(thunk,path);
          try {return Reflect.apply(f,receiver,argv);}
          catch(e) {
            assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
            assert.ok(!errors.has(e),path);
            errors.add(e);
            thunk.error=e;
            step("format","exception");
            throw e;
          }
        }
        answer=Reflect.apply(f,receiver,argv);
        assert.equal(answer,item.output,path+" "+JSON.stringify(item.options));
        if(!item.reference&&type!=="datetime")
          prior.set(item.options.dateStyle??item.options.timeStyle,answer);
        step("format",item.reference?"same":"probe");
        return answer;
      }});
    }})});
    undo.unshift(()=>Object.defineProperty(DF.prototype,"format",d));
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      step("throws","getter");
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],item.thrown,path);
      thunk={};
      const out=Reflect.apply(fn,self,args);
      assert.ok(thunk.error,path);
      assert.equal(active,"exception",path);
      thunk=undefined;
      done();
      return out;
    }});
    hook(ctx.String.prototype,"includes",{apply(fn,self,args) {
      step("probe","assert");
      const [needle,want]=item.hints[nth];
      assert.equal(self,answer,path);
      assert.deepEqual(Array.from(args),[needle],path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,want,path);
      return out;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      if(item.reference) {
        step("same","comparing");
        assert.ok(prior.has(item.reference),path);
        assert.deepEqual(Array.from(args),[answer,prior.get(item.reference),item.message],path);
        const out=Reflect.apply(fn,self,args);
        compared++;
        done();
        return out;
      }
      step("assert","checking");
      const [,want,message]=item.hints[nth++];
      assert.deepEqual(Array.from(args),[want,want,message],path);
      const out=Reflect.apply(fn,self,args);
      checked++;
      if(nth===item.hints.length) done();
      else active="probe";
      return out;
    }});
    assert.equal(script.runInContext(ctx,{timeout:4500}),undefined,path);
    assert.equal(active,"idle",path);
    assert.deepEqual([count,finished,seen.size,methods.size],[24,24,24,24],path);
    assert.deepEqual([errors.size,compared,checked],type==="datetime"?[0,0,221]:
      type==="time"?[4,16,24]:[4,16,12],path);
    return errors.size+compared+checked;
  } finally {
    for(const restore of undo) restore();
  }
}
