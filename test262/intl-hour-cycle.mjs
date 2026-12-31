import { observeZoneFailure } from "./intl-named-zone.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/hourCycle-dateStyle.js","0a1363c137f3559905cd3e9940130af8cfabe14e311e7f9e33c330f4a16ac3ca"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/hourCycle-default.js","8667903fa2969dc801b45e2505d96c878b2c15e278bad0af3b2a25c64ee749a3"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/hourCycle-timeStyle.js","49c540f9bd3bdf2fc410db1c49397eab657e0d343519d98790eb46bc80d30bc7"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/hourCycle.js","0c25a93a86d187656f311cb302022effddfeae807e51328ff09591429f8d5834"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/resolved-hour-cycle-unicode-extensions-and-options.js","98b2505030452737aaf93fd4fc3fedc06e9ba39893fc574b9aee4905017ffd2b"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/resolved-locale-with-hc-unicode.js","e92f010dbf450384abee963f38578ebdecd7d1ddbcbe18df8dcd9462103d6ed3"]
]);
const [date,defaults,time,numeric,locale,helper]=files.keys();
const lanes=new Map([
  [date,["intlHourDate",["Intl.DateTimeFormat-datetimestyle"],[],92,0]],
  [defaults,["intlHourDefault",[],[],23,0]],
  [time,["intlHourTime",["Intl.DateTimeFormat-datetimestyle","Array.prototype.includes"],["propertyHelper.js"],92,56]],
  [numeric,["intlHourCycle",["Array.prototype.includes"],["propertyHelper.js"],25,22]],
  [locale,["intlHourLocale",[],[],4,0]],
  [helper,["intlHourHelper",[],["testIntl.js"],16,0]],
]);

export const intlHourCycleSite=path=>files.has(path);
export const intlHourCycleProfile=path=>lanes.get(path)?.[0];
export const intlHourCycleMessage='Expected SameValue(«"h12"», «"h11"») to be true';
export function intlHourCycleMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  const [expected,features,includes]=lanes.get(path);
  assert.equal(profile,expected,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const styles=["full","long","medium","short"];
const cycles=["h11","h12","h23","h24"];
const short=cycles.slice(0,2);
const notes=[
  "hour12 and hourCycle options and hc Unicode extension value are present.",
  "hour12 option and hc Unicode extension value are present.",
  "hourCycle option and hc Unicode extension value are present.",
  "Only hc Unicode extension value is present.",
  "hour12 and hourCycle options are present, but no hc Unicode extension value.",
  "hourCycle option is present, but no hc Unicode extension value.",
  "hourCycle option is present, but no hc Unicode extension value.",
  "No options are present and no hc Unicode extension value."
];

function plan(ctx,path) {
  const C=ctx.Intl.DateTimeFormat;
  const list=[];
  const make=(loc,bag)=>{
    list.push(["new",loc,bag],["resolve"]);
  };
  const read=(k,v)=>list.push(["get",k,v]);
  const compare=(k,v,...msg)=>{
    read(k,v);
    list.push(["same",v,v,...msg]);
  };
  const probe=(v)=>{
    list.push(["verify","hourCycle",v],["verify","hour12",short.includes(v)]);
  };
  if(path===defaults) {
    for(const name of ["en","fr","it","ja","zh","ko","ar","hi"]) {
      const initial=["en","ko","ar","hi"].includes(name)?"h12":"h23";
      for(const [opt,v,msg] of [
        [{},initial,"hcDefault is one of [h11, h12, h23, h24]"],
        [{hour12:true},"h12","hour12 is one of [h11, h12]"],
        [{hour12:false},"h23","hour24 is one of [h23, h24]"],
      ]) {
        make(name,{hour:"numeric",...opt});
        read("hourCycle",v);
        list.push(["assert",true,msg]);
      }
      list.push(["same",initial,initial,(initial==="h12"?"hour12":"hour24")+" matches hcDefault"]);
      list.push(["same","h23","h23"],["same","h12",name==="ja"?"h11":"h12"]);
      if(name==="ja") break;
    }
    return list;
  }
  if(path===locale) {
    for(const hc of ["h11","h23"]) {
      const id="en-u-hc-h23";
      make(id,{hour:"numeric",hourCycle:hc});
      compare("locale",hc==="h23"?id:"en","Resolved locale for locale="+id+" with hourCycle="+hc);
      compare("hourCycle",hc,"Resolved hourCycle for locale="+id+" with hourCycle="+hc);
    }
    return list;
  }
  if(path===helper) {
    const base=new C().resolvedOptions().locale;
    assert.ok(["en","en-US","en-GB","de","de-DE"].includes(base),path+" "+base);
    make();
    read("locale",base);
    list.push(["base",base]);
    for(const [i,hint] of notes.entries()) {
      const id=i<4?base+"-u-hc-h11":base;
      const hour12=i%4<2?false:undefined,hourCycle=i%2===0?"h23":undefined;
      // Rows 0 and 4 have both, 1 and 5 Boolean only, 2 and 6 cycle only.
      for(const withHour of [true,false]) {
        make(id,{...(withHour?{hour:"2-digit"}:{}),hour12,hourCycle});
        compare("locale",i===3?id:base,hint+(withHour?" (With hour option.)":" (Without hour option.)"));
      }
    }
    return list;
  }
  const active=path!==date;
  const french=new C("fr",{hour:"numeric",hour12:true}).resolvedOptions().hourCycle;
  assert.ok(short.includes(french),path);
  for(const width of path===numeric?[null]:styles) {
    const k=path===date?"dateStyle":"timeStyle";
    const bag=width?{[k]:width}:{hour:"numeric"};
    if(width) {
      make([],bag);
      compare(k,width,"Should support "+k+"="+width);
    }
    const blanks=()=>{compare("hourCycle",undefined);compare("hour12",undefined);};
    for(const key of [true,false]) for(const hc of cycles) {
      make(key?"de-u-hc-"+hc:"en-US",key?bag:{...bag,hourCycle:hc});
      if(!active) { blanks(); continue; }
      compare("hourCycle",hc);
      read("hour12",short.includes(hc));
      list.push(["includes",hc],["same",short.includes(hc),short.includes(hc)]);
      if(!key||path===numeric) probe(hc);
    }
    make("en-US-u-hc-h12",{...bag,hourCycle:"h23"});
    if(active) {
      compare("hourCycle","h23");
      compare("hour12",false);
      probe("h23");
    } else blanks();
    for(const key of [false,true]) {
      make(key?"fr-u-hc-h24":"fr",key?{...bag,hour12:true}:{...bag,hour12:true,hourCycle:"h23"});
      if(active) {
        read("hourCycle",french);
        list.push(["includes",french],["assert",true]);
        compare("hour12",true);
        probe(french);
      } else blanks();
    }
    if(!width) {
      make("fr",{hourCycle:"h12",hour12:false});
      compare("hour",undefined,"Precondition: hour should not be included by default");
      blanks();
    }
  }
  return list;
}

function failure(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:4500}),e=>{
    assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
    assert.equal(e.constructor,ctx.Test262Error,path);
    assert.equal(e.message,intlHourCycleMessage,path);
    if(origin) assert.equal(e,origin(),path);
    return true;
  },path);
}

const data=value=>({value,writable:true,enumerable:true,configurable:true});

function trace(ctx,script,path) {
  const DF=ctx.Intl.DateTimeFormat,events=plan(ctx,path);
  const [,,,total,verified]=lanes.get(path);
  const undo=[],seen=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let cursor=0,checks=0,probes=0,origin,owner,proxy,record,helperOps,desc,values;
  function take(...args) {
    assert.deepEqual(args,events[cursor++],path+" event "+cursor);
  }
  function fresh(o,proto) {
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.ok(!seen.has(o),path);
    seen.add(o);
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      const [,id,opt]=events[cursor];
      const actual=Array.from(args);
      assert.equal(actual.length,id===undefined?0:opt===undefined?1:2,path);
      if(Array.isArray(id)) fresh(actual[0],ctx.Array.prototype);
      take("new",Array.isArray(id)?Array.from(actual[0]):actual[0],opt);
      let bag;
      if(opt!==undefined) {
        fresh(actual[1],ctx.Object.prototype);
        bag=checkedDateOptions(ctx,path,actual[1],opt);
        actual[1]=bag.proxy;
      }
      owner=Reflect.construct(fn,actual,target);
      if(bag) bag.at(dateOptionKeys.length);
      fresh(owner,DF.prototype);
      return owner;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      take("resolve");
      assert.equal(self,owner,path);
      assert.equal(args.length,0,path);
      record=Reflect.apply(fn,self,args);
      fresh(record,ctx.Object.prototype);
      proxy=new Proxy(record,{
        get(o,k,r) {
          const v=Reflect.get(o,k,r);
          if(helperOps) helperOps.push(["read",k,v]);
          else {
            take("get",k,v);
            assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),v===undefined?undefined:data(v),path);
          }
          return v;
        },
        set(o,k,v,r) {
          assert.ok(helperOps,path);
          helperOps.push(["set",k,v]);
          return Reflect.set(o,k,v,r);
        },
        deleteProperty(o,k) {
          assert.ok(helperOps,path);
          helperOps.push(["delete",k]);
          return Reflect.deleteProperty(o,k);
        },
      });
      return proxy;
    }});
    if(path===helper) hook(ctx,"getLocaleBaseName",{apply(fn,self,args) {
      take("base",...args);
      const base=Reflect.apply(fn,self,args);
      assert.equal(base,args[0],path);
      return base;
    }});
    function observe(tag) {
      return {apply(fn,self,args) {
        if(helperOps) return Reflect.apply(fn,self,args);
        if(tag==="same") assert.equal(self,ctx.assert,path);
        take(tag,...args);
        try {
          const out=Reflect.apply(fn,self,args);
          checks++;
          return out;
        } catch(e) {
          origin=e;
          throw e;
        }
      }};
    }
    hook(ctx.assert,"sameValue",observe("same"));
    hook(ctx,"assert",observe("assert"));
    if(verified) {
      hook(ctx.Array.prototype,"includes",{apply(fn,self,args) {
        if(helperOps) return Reflect.apply(fn,self,args);
        take("includes",...args);
        if(!values) {
          fresh(self,ctx.Array.prototype);
          values=self;
        }
        assert.equal(self,values,path);
        assert.deepEqual(Array.from(self),short,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,short.includes(args[0]),path);
        return out;
      }});
      hook(ctx,"verifyProperty",{apply(fn,self,args) {
        assert.equal(args.length,3,path);
        const [obj,k,d]=args;
        assert.equal(obj,proxy,path);
        if(!desc) {
          fresh(d,ctx.Object.prototype);
          desc=d;
        }
        assert.equal(d,desc,path);
        assert.deepEqual(Reflect.ownKeys(d),["writable","enumerable","configurable"],path);
        for(const key of Reflect.ownKeys(d)) assert.deepEqual(Object.getOwnPropertyDescriptor(d,key),data(true),path);
        const value=record[k];
        take("verify",k,value);
        assert.deepEqual(Object.getOwnPropertyDescriptor(record,k),data(value),path);
        const ops=[];
        let result;
        helperOps=ops;
        try { result=Reflect.apply(fn,self,args); }
        finally { helperOps=undefined; }
        assert.equal(result,true,path);
        assert.deepEqual(ops,[["read",k,value],["set",k,"unlikelyValue"],
          ["read",k,"unlikelyValue"],["set",k,value],["delete",k]],path);
        assert.equal(Object.hasOwn(record,k),false,path);
        probes++;
        return result;
      }});
    }
    if(path===defaults) failure(ctx,script,path,()=>origin);
    else assert.equal(script.runInContext(ctx,{timeout:4500}),path===time?true:undefined,path);
    assert.deepEqual([cursor,checks,probes],[events.length,total,verified],path);
    return checks;
  } finally {
    for(const restore of undo) restore();
  }
}

export function observeIntlHourCycle(row,script,ctx) {
  const {path}=row;
  intlHourCycleMetadata(row,intlHourCycleProfile(path));
  assert.notEqual(path,defaults);
  return trace(ctx,script,path);
}

export function observeIntlHourCycleFailure(row,script,fresh) {
  const {path}=row;
  intlHourCycleMetadata(row,"intlHourDefault");
  const raw=fresh();
  failure(raw,script,path);
  const independent=fresh();
  assert.notEqual(independent,raw,path);
  assert.equal(trace(independent,script,path),23,path);
  return 1;
}

export function checkIntlHourDefault(row,source,harness) {
  return observeZoneFailure(row,source,harness,observeIntlHourCycleFailure);
}
