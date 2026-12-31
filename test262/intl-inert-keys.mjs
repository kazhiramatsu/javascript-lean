import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/ignore-invalid-unicode-ext-values.js","d8bd12a399ff16e304928c53c0b82cc27871a7dfcd6f64a9e1ab3b96d6301229"],
  ["test/intl402/DateTimeFormat/ignore-invalid-unicode-ext-values.js","8d40681c4e41063dd635848e115b98510fd7e8cddcfc06f95525200ea811edac"]
]);
const date=path=>path.includes("/DateTimeFormat/");
export const intlInertKeysSite=path=>paths.has(path);
export const intlInertKeysProfile=path=>!paths.has(path)?undefined:
  date(path)?"intlInertKeysDate":"intlInertKeys";

export function intlInertKeysMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlInertKeysProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const stamp="1989-11-09T17:57:00Z",epoch=Date.UTC(1989,10,9,17,57);
const locales=["ja-JP","zh-Hans-CN","zh-Hant-TW"];

function snapshot(ctx,options,path) {
  assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
  return Reflect.ownKeys(options).map(k=>{
    const d=Object.getOwnPropertyDescriptor(options,k);
    assert.equal(typeof k,"string",path);
    assert.ok(d.writable&&d.enumerable&&d.configurable,path);
    assert.ok(["string","number","boolean"].includes(typeof d.value),path);
    return [k,d.value];
  });
}

function plan(ctx,path) {
  assert.ok(paths.has(path),path);
  const service=date(path)?"DateTimeFormat":"NumberFormat";
  const values={cu:["USD","EUR","JPY","CNY","TWD","invalid"],
                nu:["native","traditio","finance","invalid"]};
  if(date(path)) values.tz=["usnavajo","utcw01","aumel","uslax","usnyc","deber","invalid"];
  const nu=new Set(ctx.Intl.supportedValuesOf("numberingSystem"));
  for(const v of values.nu) assert.ok(!nu.has(v),path);
  const events=[];
  if(date(path)) events.push(["parse"],["date"]);
  let count=0;
  for(const l of locales) {
    const nf=new ctx.Intl[service]([l]),base=nf.resolvedOptions();
    assert.ok(nu.has(base.numberingSystem)&&base.locale.length>0,path);
    assert.equal(ctx.Intl.getCanonicalLocales(l)[0],l,path);
    const fields=snapshot(ctx,base,path),json=JSON.stringify(base);
    const printed=nf.format(date(path)?new ctx.Date(epoch):1234567.89);
    assert.equal(typeof printed,"string",path);
    events.push(["new",l],["resolve",fields],["json",json],["get"],["format",printed],["keys"]);
    for(const [key,items] of Object.entries(values)) for(const v of items) {
      const request=l+"-u-"+key+"-"+v;
      const canonical=ctx.Intl.getCanonicalLocales([request]);
      assert.equal(canonical.length,1,path);
      assert.ok(canonical[0].startsWith(l+"-u-"+key+"-"),path);
      if(key==="nu") assert.equal(canonical[0],request,path);
      const suffix=" by key "+key+"; value "+v+".";
      events.push(["new",request],["resolve",fields],
        ["check",base.locale,"Locale "+base.locale+" is affected"+suffix],
        ["json",json],["json",json],["check",json,"Resolved options "+json+" are affected"+suffix],
        ["get"],["format",printed],["get"],["format",printed],
        ["check",printed,"Formatted value "+printed+" is affected"+suffix]);
      count+=3;
    }
  }
  assert.equal(count,date(path)?153:90,path);
  return {service,values,events,count};
}
export function preflightIntlInertKeys(ctx,path) { return plan(ctx,path).count; }

export function traceIntlInertKeys(ctx,script,path) {
  const {service,values,events,count}=plan(ctx,path),undo=[],seen=new Set();
  const proto=ctx.Intl[service].prototype;
  const hook=(o,k,handler)=>hookNumberUnit(undo,o,k,handler,path);
  let step=0,checks=0,current,options,cache,input=1234567.89;
  function pop(kind) {
    const event=events[step++];
    assert.equal(event?.[0],kind,path+" event "+step);
    return event.slice(1);
  }
  function fresh(x) { assert.ok(!seen.has(x),path);seen.add(x); }
  function list(a,expected) {
    fresh(a);
    assert.ok(Array.isArray(a),path);
    assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(a),expected,path);
  }
  try {
    if(date(path)) {
      hook(ctx.Date,"parse",{apply(fn,self,args) {
        pop("parse");
        assert.equal(self,ctx.Date,path);
        assert.deepEqual(Array.from(args),[stamp],path);
        const v=Reflect.apply(fn,self,args);
        assert.equal(v,epoch,path);
        return v;
      }});
      hook(ctx,"Date",{construct(fn,args,target) {
        pop("date");
        assert.equal(target,ctx.Date,path);
        assert.deepEqual(Array.from(args),[epoch],path);
        input=Reflect.construct(fn,args,target);
        assert.equal(input.getTime(),epoch,path);
        return input;
      }});
    }
    hook(ctx.Intl,service,{construct(fn,args,target) {
      const [name]=pop("new");
      assert.equal(target,ctx.Intl[service],path);
      assert.equal(args.length,1,path);
      list(args[0],[name]);
      current=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(current),proto,path);
      fresh(current);
      cache=undefined;
      return current;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      const [fields]=pop("resolve");
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      options=Reflect.apply(fn,self,args);
      fresh(options);
      assert.deepEqual(snapshot(ctx,options,path),fields,path);
      return options;
    }});
    hook(ctx.JSON,"stringify",{apply(fn,self,args) {
      const [wanted]=pop("json");
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],options,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,wanted,path);
      return result;
    }});
    hook(ctx.Object,"getOwnPropertyNames",{apply(fn,self,args) {
      pop("keys");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      fresh(args[0]);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      const result=Reflect.apply(fn,self,args);
      list(result,Object.keys(values));
      for(const k of Object.keys(values)) list(args[0][k],values[k]);
      return result;
    }});
    const d=Object.getOwnPropertyDescriptor(proto,"format");
    Object.defineProperty(proto,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
      pop("get");
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      const bound=Reflect.apply(fn,self,args);
      if(!cache) {
        fresh(bound);
        const wrapped=new Proxy(bound,{apply(fn,receiver,args) {
          const [wanted]=pop("format");
          assert.equal(receiver,current,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],input,path);
          const result=Reflect.apply(fn,receiver,args);
          assert.equal(result,wanted,path);
          return result;
        }});
        cache={bound,wrapped};
      }
      assert.equal(bound,cache.bound,path);
      return cache.wrapped;
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",d));
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [want,message]=pop("check");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[want,want,message],path);
      checks++;
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(step,events.length,path);
    assert.equal(checks,count,path);
    return checks;
  } finally {
    for(const restore of undo) restore();
  }
}
